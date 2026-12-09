import Proofs.FastVerify

/-!
# Vacuity audit: hand-made instances for theorems whose bounds interact

Not imported by `lean/Proofs.lean`; compile with `lake env lean Proofs/Vacuity/MixedBounds.lean` against the built libraries
(bench/results/2026-12-08-vacuity-audit.md). Each declaration applies the theorem to concrete arguments and discharges every
hypothesis in the kernel (`decide`, `decide +kernel`, `omega`), so the hypotheses hold together on that input. These are the
statements the automatic generator of `scripts/vacuity-audit.sh --witness` could not instantiate and whose hypotheses mix a
lower and an upper bound, a product constraint, or a parameter at the edge of its range.
-/

open Aeneas Aeneas.Std RustM
open Impl

namespace Proofs.Vacuity.Mixed

/-- `sp.k ≤ 8` and `k + ℓ < 256` at the ML-DSA-87 edge (`k = 8`). -/
def expand_a_x4_eq_87 :=
  Proofs.expand_a_x4_eq Spec.ML_DSA_87 8#usize 7#usize (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (Array.repeat 32#usize 0#u8)

def expand_a_x4_eq_44 :=
  Proofs.expand_a_x4_eq Spec.ML_DSA_44 4#usize 4#usize (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (Array.repeat 32#usize 0#u8)

/-- `0 < LEN`, `LEN · ITER = 128`, `m + ITER < 256`, `LazyBounded Bin w` with `Bin + 2q ≤ 2³²`: LEN = 1, ITER = 128, m = 0,
Bin = q, w = 0 (the first lazy NTT layer; a zero bound `Bin = 0` would make `LazyBounded` unsatisfiable). -/
def lazy_layer_first :=
  Proofs.lazy_layer_spec 1#usize 128#usize (by decide) (by decide) (Array.repeat 256#usize 0#u32) 8380417
    (by intro x hx; rw [Array.repeat_val] at hx; obtain ⟨-, rfl⟩ := List.mem_replicate.1 hx; decide) (by decide) 0#usize (by decide)

/-- `p < 168` and `168·b + p < 3·N`: b = 0, p = 167, N = 56 (the last byte of the first block). -/
def shake_stream_edge :=
  Proofs.shake_stream (List.replicate 34 0) (by decide) 56 0 167 (by decide) (by decide)

/-- `t < |M| / 136` and `j < 136`: M of 272 bytes, t = 1, j = 135. -/
def blkT_getD_full_edge :=
  Proofs.blkT_getD_full (List.replicate 272 0) 1 (by rw [List.length_replicate]; decide) 135 (by decide)

/-- `n ≤ 2048` and `q + 5 ≤ Usize.max`: n = 2048, q = 0. -/
def tr_groups_ok_edge :=
  Proofs.tr_groups_ok 2048#usize 0#usize (by decide) (by have := Usize.cMax_bound_concrete.1; simp; omega)

end Proofs.Vacuity.Mixed

#print axioms Proofs.Vacuity.Mixed.expand_a_x4_eq_87
#print axioms Proofs.Vacuity.Mixed.expand_a_x4_eq_44
#print axioms Proofs.Vacuity.Mixed.lazy_layer_first
#print axioms Proofs.Vacuity.Mixed.shake_stream_edge
#print axioms Proofs.Vacuity.Mixed.blkT_getD_full_edge
#print axioms Proofs.Vacuity.Mixed.tr_groups_ok_edge
