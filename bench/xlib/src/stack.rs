//! Peak stack of one call, by stack painting (as tools/stack/dynamic, for every library): the call runs on a fresh thread
//! with a 16 MiB stack; the 12 MiB below the current stack pointer are filled with a pattern first, and afterwards the lowest
//! overwritten word is the high-water mark. The number is measured from the stack pointer just before the closure is called,
//! so it includes the closure's frame (the output buffers: pk + sk, or the signature) and everything the library calls.
//! Heap use is not measured.
use std::arch::asm;

const THREAD_STACK: usize = 16 << 20;
const PAINT: usize = 12 << 20;
const PATTERN: u64 = 0xA5A5_A5A5_A5A5_A5A5;

#[inline(always)]
fn read_sp() -> usize {
    let sp: usize;
    #[cfg(target_arch = "x86_64")]
    unsafe {
        asm!("mov {}, rsp", out(reg) sp, options(nomem, nostack, preserves_flags))
    };
    #[cfg(target_arch = "aarch64")]
    unsafe {
        asm!("mov {}, sp", out(reg) sp, options(nomem, nostack, preserves_flags))
    };
    sp
}

#[inline(never)]
fn measure(f: &mut (dyn FnMut() + Send)) -> usize {
    let sp0 = read_sp();
    let top = (sp0 - 64) & !7;
    let bottom = top - PAINT;
    let mut a = bottom;
    while a < top {
        unsafe { (a as *mut u64).write_volatile(PATTERN) };
        a += 8;
    }
    f();
    let mut a = bottom;
    while a < top && unsafe { (a as *const u64).read_volatile() } == PATTERN {
        a += 8;
    }
    if a == bottom { usize::MAX } else { sp0 - a }
}

/// Peak stack of `f`, the largest of three runs (each on its own fresh thread).
pub fn peak(f: Box<dyn FnMut() + Send>) -> usize {
    let mut f = Some(f);
    let mut best = 0;
    for _ in 0..3 {
        let g = f.take().unwrap();
        let (bytes, g) = std::thread::Builder::new()
            .stack_size(THREAD_STACK)
            .spawn(move || {
                let mut g = g;
                (measure(&mut *g), g)
            })
            .unwrap()
            .join()
            .unwrap();
        best = best.max(bytes);
        f = Some(g);
    }
    best
}
