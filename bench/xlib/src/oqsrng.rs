//! liboqs draws its keygen seed and its signing randomness from `OQS_randombytes`. This routes that to a one-shot value
//! armed by the harness right before each call, so liboqs gets the same seed and rnd as every other library. A call that asks
//! for bytes with nothing armed, or for anything but 32 bytes, aborts the process: the harness never feeds it stale or
//! made-up randomness, and `consumed()` after each call shows that it asked exactly once.
use std::cell::Cell;

thread_local! {
    static NEXT: Cell<Option<[u8; 32]>> = const { Cell::new(None) };
}

unsafe extern "C" fn randombytes(out: *mut u8, len: usize) {
    match NEXT.with(|c| c.take()) {
        Some(b) if len == 32 => unsafe { std::ptr::copy_nonoverlapping(b.as_ptr(), out, 32) },
        v => {
            eprintln!("liboqs asked for {len} random bytes (armed: {})", v.is_some());
            std::process::abort();
        }
    }
}

pub fn init() {
    unsafe {
        oqs_sys::common::OQS_init();
        oqs_sys::rand::OQS_randombytes_custom_algorithm(Some(randombytes));
    }
}

pub fn arm(b: &[u8; 32]) {
    NEXT.with(|c| c.set(Some(*b)));
}

pub fn consumed() -> bool {
    NEXT.with(|c| c.get().is_none())
}

pub fn ok(rc: oqs_sys::common::OQS_STATUS) -> bool {
    rc == oqs_sys::common::OQS_STATUS::OQS_SUCCESS
}
