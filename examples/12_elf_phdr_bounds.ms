// Flagship 12: Android / Chrome / gVisor ELF64 `PT_LOAD` Sandbox Loader Validator
// Proves binary loader arithmetic cannot wrap 64-bit segment sizes, overflow `p_offset + p_filesz`,
// divide by zero alignment (`p_align`), or map non-canonical kernel address space:
// - `@total`, `@never_panics`, `uses []`.

record ElfSegment {
    ok: bool,
    p_offset: u64,
    p_vaddr: u64,
    p_filesz: u64,
    p_memsz: u64,
    invariant {
        p_filesz <= p_memsz
        && p_memsz <= 1073741824
        && p_vaddr <= 140737488355327
        && p_vaddr + p_memsz <= 140737488355328
    }
}

@total
@never_panics
pub fn phdr_table_fits(e_phoff: u64, e_phentsize: u64, e_phnum: u64, file_len: u64) -> bool
    uses []
    requires { e_phentsize == 56 && e_phnum <= 1024 && file_len <= 1073741824 }
{
    if e_phoff > file_len {
        return false;
    }
    e_phnum * 56 <= file_len - e_phoff
}

@total
@never_panics
pub fn validate_pt_load(
    p_offset: u64,
    p_vaddr: u64,
    p_filesz: u64,
    p_memsz: u64,
    p_align: u64,
    file_len: u64,
) -> ElfSegment
    uses []
    requires { file_len <= 1073741824 }
    ensures {
        result.p_filesz <= result.p_memsz
        && result.p_memsz <= 1073741824
        && result.p_vaddr + result.p_memsz <= 140737488355328
    }
{
    if p_filesz > p_memsz || p_memsz > 1073741824 {
        return ElfSegment { ok: false, p_offset: 0, p_vaddr: 0, p_filesz: 0, p_memsz: 0 };
    }
    if p_offset > file_len {
        return ElfSegment { ok: false, p_offset: 0, p_vaddr: 0, p_filesz: 0, p_memsz: 0 };
    }
    if p_filesz > file_len - p_offset {
        return ElfSegment { ok: false, p_offset: 0, p_vaddr: 0, p_filesz: 0, p_memsz: 0 };
    }
    if p_vaddr > 140737488355327 {
        return ElfSegment { ok: false, p_offset: 0, p_vaddr: 0, p_filesz: 0, p_memsz: 0 };
    }
    if p_memsz > 140737488355328 - p_vaddr {
        return ElfSegment { ok: false, p_offset: 0, p_vaddr: 0, p_filesz: 0, p_memsz: 0 };
    }
    if p_align == 0 {
        return ElfSegment { ok: false, p_offset: 0, p_vaddr: 0, p_filesz: 0, p_memsz: 0 };
    }
    if (p_align & (p_align - 1)) != 0 {
        return ElfSegment { ok: false, p_offset: 0, p_vaddr: 0, p_filesz: 0, p_memsz: 0 };
    }
    if (p_offset % p_align) != (p_vaddr % p_align) {
        return ElfSegment { ok: false, p_offset: 0, p_vaddr: 0, p_filesz: 0, p_memsz: 0 };
    }

    ElfSegment {
        ok: true,
        p_offset: p_offset,
        p_vaddr: p_vaddr,
        p_filesz: p_filesz,
        p_memsz: p_memsz,
    }
}

@test elf_loader_sandbox_vectors {
    // ELF header table fit check (rejects overflow `phoff + phnum * 56 > file_len`)
    assert!(phdr_table_fits(64, 56, 8, 4096));
    assert!(!phdr_table_fits(4000, 56, 8, 4096));

    // Valid 4KiB page-aligned PT_LOAD segment (`offset=4096`, `vaddr=4198400`, `filesz=512`, `memsz=1024`)
    let ok_seg = validate_pt_load(4096, 4198400, 512, 1024, 4096, 65536);
    assert!(ok_seg.ok && ok_seg.p_filesz == 512 && ok_seg.p_memsz == 1024);

    // Classic loader attacks MUST fail safely:
    // 1. filesz > memsz
    assert!(!validate_pt_load(0, 4096, 2048, 1024, 4096, 65536).ok);
    // 2. offset + filesz exceeds file length
    assert!(!validate_pt_load(65000, 4096, 1024, 1024, 4096, 65536).ok);
    // 3. p_align == 0 (division-by-zero trap attempt)
    assert!(!validate_pt_load(4096, 4096, 512, 512, 0, 65536).ok);
    // 4. Non-canonical kernel address boundary overflow
    assert!(!validate_pt_load(0, 140737488355320, 16, 64, 8, 65536).ok);
}
