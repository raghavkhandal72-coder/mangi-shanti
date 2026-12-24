// Flagship 07: Verified AI Agent MCP Path-Traversal & Linear Capability Firewall
// Google DeepMind / Antigravity / Google Cloud Agent Security showcase:
// - Pure (`uses []`, `@total`, `@never_panics`) relative-path validator blocking empty paths,
//   absolute roots (`/` / `\`), drive prefixes (`:`), NUL/control bytes, and `..`/`.` traversal,
// - Linear `ToolLease` capability token enforcing strict budget conservation (`remaining + used == max_calls`)
//   and mandatory runtime `[audit]` trail on every allow and deny decision.

linear record ToolLease {
    remaining: u64,
    used: u64,
    max_calls: u64,
    last_allowed: bool,
    invariant {
        max_calls >= 1
        && max_calls <= 1000
        && remaining <= max_calls
        && used <= max_calls
        && remaining + used == max_calls
    }
}

@total
@never_panics
pub fn validate_agent_relpath(path: bytes) -> bool
    uses []
    requires { len(path) <= 256 }
{
    let n: u64 = len(path);
    if n == 0 {
        return false;
    }
    let first: u8 = path[0];
    if first == 47 || first == 92 {
        return false;
    }

    let mut at_seg: u64 = 1;
    let mut dots: u64 = 0;
    let mut prev_slash: u64 = 0;
    let mut i: u64 = 0;

    while i < n
        invariant {
            i <= n
            && n == len(path)
            && n <= 256
            && at_seg <= 1
            && dots <= 2
            && prev_slash <= 1
        }
        decreases { n - i }
    {
        let b: u8 = path[i];
        // Reject NUL, ASCII control bytes (< 32), DEL (127), `:` (58), `\` (92)
        if b < 32 || b >= 127 || b == 58 || b == 92 {
            return false;
        }
        if b == 47 {
            if prev_slash == 1 {
                return false;
            }
            if at_seg == 1 && (dots == 1 || dots == 2) {
                return false;
            }
            at_seg = 1;
            dots = 0;
            prev_slash = 1;
        } else {
            prev_slash = 0;
            if b == 46 {
                if at_seg == 1 && dots < 2 {
                    dots += 1;
                } else {
                    if at_seg == 1 {
                        at_seg = 0;
                    }
                }
            } else {
                at_seg = 0;
                dots = 0;
            }
        }
        i += 1;
    }

    if prev_slash == 1 {
        return false;
    }
    if at_seg == 1 && (dots == 1 || dots == 2) {
        return false;
    }
    true
}

@total
@never_panics
pub fn open_tool_lease(max_calls: u64) -> ToolLease
    uses [audit]
    requires { max_calls >= 1 && max_calls <= 1000 }
    ensures { result.max_calls == max_calls && result.remaining == max_calls && result.used == 0 }
{
    audit_event(900, max_calls);
    ToolLease {
        remaining: max_calls,
        used: 0,
        max_calls: max_calls,
        last_allowed: false,
    }
}

@total
@never_panics
pub fn authorize_tool_call(lease: ToolLease, relpath: bytes, op_code: u64) -> ToolLease
    uses [audit]
    requires { op_code <= 99 }
    ensures { result.max_calls == old(lease).max_calls }
{
    let ToolLease { remaining, used, max_calls, last_allowed } = lease;
    let mut allowed: bool = false;
    if remaining >= 1 && len(relpath) <= 256 {
        if validate_agent_relpath(relpath) {
            allowed = true;
        }
    }

    if allowed && remaining >= 1 && used < max_calls {
        audit_event(1000 + op_code, remaining - 1);
        return ToolLease {
            remaining: remaining - 1,
            used: used + 1,
            max_calls: max_calls,
            last_allowed: true,
        };
    }

    audit_event(2000 + op_code, remaining);
    ToolLease {
        remaining: remaining,
        used: used,
        max_calls: max_calls,
        last_allowed: false,
    }
}

@total
@never_panics
pub fn close_tool_lease(lease: ToolLease) -> u64
    uses [audit]
    ensures { result == old(lease).used }
{
    let ToolLease { remaining, used, max_calls, last_allowed } = lease;
    audit_event(999, used);
    used
}

@test mcp_policy_and_lease_lifecycle {
    // Reject traversal, absolute paths, drive colons, and control bytes
    assert!(!validate_agent_relpath(b"../etc/passwd"));
    assert!(!validate_agent_relpath(b"crates/../../secret.txt"));
    assert!(!validate_agent_relpath(b"/var/run/docker.sock"));
    assert!(!validate_agent_relpath(b"C:\\Windows\\win.ini"));
    assert!(!validate_agent_relpath(b"safe/file\x00.txt"));
    assert!(!validate_agent_relpath(b".."));
    assert!(validate_agent_relpath(b"crates/ms-prover/src/verify.rs"));

    // Linear ToolLease enforces exact capability accounting across allow & deny paths
    let l0 = open_tool_lease(2);
    let l1 = authorize_tool_call(l0, b"../secrets.env", 1);
    assert!(!l1.last_allowed && l1.remaining == 2 && l1.used == 0);

    let l2 = authorize_tool_call(l1, b"crates/ms-prover/src/verify.rs", 2);
    assert!(l2.last_allowed && l2.remaining == 1 && l2.used == 1);

    let l3 = authorize_tool_call(l2, b"examples/06_quic_wire.ms", 3);
    assert!(l3.last_allowed && l3.remaining == 0 && l3.used == 2);

    // Budget exhausted -> denied while conserving remaining + used == 2
    let l4 = authorize_tool_call(l3, b"examples/01_varint_wire.ms", 4);
    assert!(!l4.last_allowed && l4.remaining == 0 && l4.used == 2);

    let total_used: u64 = close_tool_lease(l4);
    assert!(total_used == 2);
}
