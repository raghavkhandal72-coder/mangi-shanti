// Flagship 17: Proactive AI Agent Kill-Switch Latch & Linear Human-Approval Gate
// MeitY India AI Governance Guidelines (Nov 2025) & Control-Room Defense:
// Unlike reactive 35-second kill switches that cannot undo executed external side effects,
// this module proves linearly (`linear record`) that:
//   1. Every external op consumes a non-duplicable `HumanApprovalToken`,
//   2. Once `halted == true`, ZERO external actions can pass `authorize_external_op`,
//   3. Budget conservation (`remaining_ops + approved_ops == cap_ops`) holds on every path,
//   4. Every allow, deny, and emergency halt emits mandatory `[audit]` telemetry.

linear record KillSwitchLatch {
    halted: bool,
    remaining_ops: u64,
    approved_ops: u64,
    blocked_ops: u64,
    cap_ops: u64,
    human_verified_ops: u64,
    invariant {
        cap_ops >= 1
        && cap_ops <= 1000
        && remaining_ops <= cap_ops
        && approved_ops <= cap_ops
        && remaining_ops + approved_ops == cap_ops
        && blocked_ops <= 10000
        && human_verified_ops <= approved_ops
    }
}

linear record HumanApprovalToken {
    ticket_id: u64,
    max_cost: u64,
    used_cost: u64,
    invariant {
        ticket_id >= 1
        && max_cost >= 1
        && max_cost <= 100
        && used_cost <= max_cost
    }
}

@total
@never_panics
pub fn open_killswitch(cap_ops: u64) -> KillSwitchLatch
    uses [audit]
    requires { cap_ops >= 1 && cap_ops <= 1000 }
    ensures {
        !result.halted
        && result.remaining_ops == cap_ops
        && result.approved_ops == 0
        && result.blocked_ops == 0
        && result.cap_ops == cap_ops
        && result.human_verified_ops == 0
    }
{
    audit_event(100, cap_ops);
    KillSwitchLatch {
        halted: false,
        remaining_ops: cap_ops,
        approved_ops: 0,
        blocked_ops: 0,
        cap_ops: cap_ops,
        human_verified_ops: 0,
    }
}

@total
@never_panics
pub fn issue_human_approval(ticket_id: u64, max_cost: u64) -> HumanApprovalToken
    uses [audit]
    requires { ticket_id >= 1 && max_cost >= 1 && max_cost <= 100 }
    ensures {
        result.ticket_id == ticket_id
        && result.max_cost == max_cost
        && result.used_cost == 0
    }
{
    audit_event(101, ticket_id);
    HumanApprovalToken {
        ticket_id: ticket_id,
        max_cost: max_cost,
        used_cost: 0,
    }
}

@total
@never_panics
pub fn authorize_external_op(
    latch: KillSwitchLatch,
    tok: HumanApprovalToken,
    op_cost: u64
) -> KillSwitchLatch
    uses [audit]
    requires { op_cost >= 1 && op_cost <= 100 }
    ensures {
        result.cap_ops == old(latch.cap_ops)
        && result.remaining_ops + result.approved_ops == result.cap_ops
        && (old(latch.halted) ==> result.approved_ops == old(latch.approved_ops))
    }
{
    let KillSwitchLatch {
        halted,
        remaining_ops,
        approved_ops,
        blocked_ops,
        cap_ops,
        human_verified_ops,
    } = latch;
    let HumanApprovalToken { ticket_id, max_cost, used_cost } = tok;

    let cost_ok: bool = (used_cost + op_cost) <= max_cost;
    if !halted && remaining_ops >= 1 && cost_ok {
        audit_event(102, ticket_id);
        return KillSwitchLatch {
            halted: false,
            remaining_ops: remaining_ops - 1,
            approved_ops: approved_ops + 1,
            blocked_ops: blocked_ops,
            cap_ops: cap_ops,
            human_verified_ops: human_verified_ops + 1,
        };
    }

    audit_event(103, ticket_id);
    let mut next_blocked: u64 = blocked_ops;
    if blocked_ops < 10000 {
        next_blocked = blocked_ops + 1;
    }
    KillSwitchLatch {
        halted: halted,
        remaining_ops: remaining_ops,
        approved_ops: approved_ops,
        blocked_ops: next_blocked,
        cap_ops: cap_ops,
        human_verified_ops: human_verified_ops,
    }
}

@total
@never_panics
pub fn trigger_emergency_halt(latch: KillSwitchLatch, reason_code: u64) -> KillSwitchLatch
    uses [audit]
    ensures {
        result.halted
        && result.cap_ops == old(latch.cap_ops)
        && result.remaining_ops == old(latch.remaining_ops)
        && result.approved_ops == old(latch.approved_ops)
    }
{
    let KillSwitchLatch {
        halted,
        remaining_ops,
        approved_ops,
        blocked_ops,
        cap_ops,
        human_verified_ops,
    } = latch;
    let _was: bool = halted;
    audit_event(199, reason_code);
    KillSwitchLatch {
        halted: true,
        remaining_ops: remaining_ops,
        approved_ops: approved_ops,
        blocked_ops: blocked_ops,
        cap_ops: cap_ops,
        human_verified_ops: human_verified_ops,
    }
}

@total
@never_panics
pub fn close_killswitch(latch: KillSwitchLatch) -> u64
    uses [audit]
    ensures { result <= 1000 }
{
    let KillSwitchLatch {
        halted,
        remaining_ops,
        approved_ops,
        blocked_ops,
        cap_ops,
        human_verified_ops,
    } = latch;
    let _h: bool = halted;
    let _r: u64 = remaining_ops;
    let _b: u64 = blocked_ops;
    let _c: u64 = cap_ops;
    let _hv: u64 = human_verified_ops;
    audit_event(104, approved_ops);
    approved_ops
}

@test check_killswitch_and_human_gate {
    let l0: KillSwitchLatch = open_killswitch(3);
    let t1: HumanApprovalToken = issue_human_approval(9001, 10);
    let l1: KillSwitchLatch = authorize_external_op(l0, t1, 5);
    assert!(l1.approved_ops == 1 && l1.remaining_ops == 2 && !l1.halted);

    let l2: KillSwitchLatch = trigger_emergency_halt(l1, 777);
    assert!(l2.halted);

    let t2: HumanApprovalToken = issue_human_approval(9002, 10);
    let l3: KillSwitchLatch = authorize_external_op(l2, t2, 1);
    assert!(l3.halted && l3.approved_ops == 1 && l3.blocked_ops == 1);

    let final_approved: u64 = close_killswitch(l3);
    assert!(final_approved == 1);
}
