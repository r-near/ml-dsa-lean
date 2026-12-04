import ImplZ

/-!
# The wipes of the `zeroize` build

Each wipe the crate runs (`src/wipe.rs`, `Shake::wipe` in `src/keccak.rs` and the helpers in `src/keygen.rs` and
`src/sign.rs` that call them) returns its buffers all zero: `Array.repeat n 0`, whose every entry is 0
(`repeat_entries`), for every input, and never fails or diverges.

What these theorems do not say: the model has no memory, so a buffer a wipe returns and the program then drops (a dead
local) is not observable in it, and nothing here says that the bytes of the old buffer are gone from the machine. That each
wipe call is made, on which value and where, is what the extracted bodies (`lean/ImplZ/Funs.lean`) show; that the calls
change nothing the program computes is lean/ProofsZ/Eq. The volatile writes that make the stores survive the optimizer are
outside the extraction (`cfg(not(miri))`, see `src/wipe.rs`) and write zeros over a buffer that is already zero.
-/

open Aeneas Aeneas.Std RustM

namespace ProofsZ.Wipe

/-- Every entry of `Array.repeat n v` is `v`. -/
theorem repeat_entries {α : Type} (n : Usize) (v : α) : ∀ k, k < n.val → (Array.repeat n v).val[k]? = some v := by
  intro k hk
  rw [Array.repeat_val, List.getElem?_replicate, if_pos hk]

theorem wipe_bytes {N : Usize} (x : Array U8 N) : ImplZ.wipe.wipe_bytes x = ok (Array.repeat N 0#u8) := rfl

theorem wipe_poly (x : Array U32 256#usize) : ImplZ.wipe.wipe_poly x = ok (Array.repeat 256#usize 0#u32) := rfl

theorem wipe_vec {K : Usize} (x : Array (Array U32 256#usize) K) :
    ImplZ.wipe.wipe_vec x = ok (Array.repeat K (Array.repeat 256#usize 0#u32)) := rfl

theorem wipe_hint {K : Usize} (x : Array (Array Bool 256#usize) K) :
    ImplZ.wipe.wipe_hint x = ok (Array.repeat K (Array.repeat 256#usize false)) := rfl

/-- The sponge's state words and its position are zero; its rate, a constant of the instance, is kept. -/
theorem shake_wipe (h : Impl.keccak.Shake) :
    ImplZ.keccak.Shake.wipe h = ok { h with state := Array.repeat 25#usize 0#u64, pos := 0#usize } := rfl

theorem wipe_rho_pp (x : Array U8 64#usize) : ImplZ.sign.wipe_rho_pp x = ok (Array.repeat 64#usize 0#u8) := rfl

theorem keygen_wipe_keygen {K L : Usize} (expanded : Array U8 128#usize) (rho_prime : Array U8 64#usize)
    (key : Array U8 32#usize) (s1 : Array (Array U32 256#usize) L) (s2 t0 t : Array (Array U32 256#usize) K) :
    ImplZ.keygen.wipe_keygen expanded rho_prime key s1 s2 t0 t =
      ok (Array.repeat 128#usize 0#u8, Array.repeat 64#usize 0#u8, Array.repeat 32#usize 0#u8,
        Array.repeat L (Array.repeat 256#usize 0#u32), Array.repeat K (Array.repeat 256#usize 0#u32),
        Array.repeat K (Array.repeat 256#usize 0#u32), Array.repeat K (Array.repeat 256#usize 0#u32)) := rfl

/-- The secret parts of a decoded key (K, s1, s2, t0) are zero; ρ and tr, which the public key determines, are kept. -/
theorem keygen_wipe_decoded {K L : Usize} (dec : Impl.encode.SecretKey K L) :
    ImplZ.keygen.wipe_decoded dec =
      ok { dec with
        key := Array.repeat 32#usize 0#u8
        s1 := Array.repeat L (Array.repeat 256#usize 0#u32)
        s2 := Array.repeat K (Array.repeat 256#usize 0#u32)
        t0 := Array.repeat K (Array.repeat 256#usize 0#u32) } := rfl

theorem sign_wipe_decoded {K L : Usize} (dec : Impl.encode.SecretKey K L) :
    ImplZ.sign.wipe_decoded dec =
      ok { dec with
        key := Array.repeat 32#usize 0#u8
        s1 := Array.repeat L (Array.repeat 256#usize 0#u32)
        s2 := Array.repeat K (Array.repeat 256#usize 0#u32)
        t0 := Array.repeat K (Array.repeat 256#usize 0#u32) } := rfl

theorem sign_wipe_attempt {K L : Usize} (y : Array (Array U32 256#usize) L) (w : Array (Array U32 256#usize) K)
    (c_hat : Array U32 256#usize) (w_cs2 r0 : Array (Array U32 256#usize) K) :
    ImplZ.sign.wipe_attempt y w c_hat w_cs2 r0 =
      ok (Array.repeat L (Array.repeat 256#usize 0#u32), Array.repeat K (Array.repeat 256#usize 0#u32),
        Array.repeat 256#usize 0#u32, Array.repeat K (Array.repeat 256#usize 0#u32),
        Array.repeat K (Array.repeat 256#usize 0#u32)) := rfl

/-- The secret parts of a prepared key (ŝ1, ŝ2, t̂0, K) are zero; Â and tr are kept. -/
theorem sign_wipe_prepared_sk {K L : Usize} (ps : Impl.sign.PreparedSk K L) :
    ImplZ.sign.wipe_prepared_sk ps =
      ok { ps with
        s1_hat := Array.repeat L (Array.repeat 256#usize 0#u32)
        s2_hat := Array.repeat K (Array.repeat 256#usize 0#u32)
        t0_hat := Array.repeat K (Array.repeat 256#usize 0#u32)
        key := Array.repeat 32#usize 0#u8 } := rfl

end ProofsZ.Wipe
