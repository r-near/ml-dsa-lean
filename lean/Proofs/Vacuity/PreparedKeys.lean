import Proofs.Witnesses
import Proofs.PreparedVerify
import Proofs.PreparedSign
import Proofs.Divergence

/-!
# Vacuity audit: the prepared-key premise holds for all three parameter sets

Not imported by `lean/Proofs.lean`; compile with `lake env lean Proofs/Vacuity/PreparedKeys.lean` against the built libraries
(bench/results/2026-12-08-vacuity-audit.md).

The twelve prepared-key `*_exact` theorems, the prepared `*_div_iff` and `*_eq` theorems all assume
`api.verifying_key_NN pk = ok vk` (or `api.signing_key_NN sk = ok ssk`). Here that premise is shown to hold for the
all-zero key, for ML-DSA-44, 65 and 87, from the premise-free `verifying_key_NN_div_iff` / `signing_key_NN_div_iff` and
`*_not_fail` theorems and 56 kernel evaluations of `RejNTTPoly` on the all-zero seed (fuel 512; the 44 and 65 index ranges
are subsets of the 87 one). Nothing is evaluated on the Rust side.
-/

open Aeneas Aeneas.Std RustM
open Impl

namespace Proofs.Vacuity

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rej_ntt_z_0_0 :
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 0 0)).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rej_ntt_z_0_1 :
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 0 1)).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rej_ntt_z_0_2 :
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 0 2)).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rej_ntt_z_0_3 :
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 0 3)).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rej_ntt_z_0_4 :
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 0 4)).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rej_ntt_z_0_5 :
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 0 5)).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rej_ntt_z_0_6 :
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 0 6)).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rej_ntt_z_1_0 :
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 1 0)).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rej_ntt_z_1_1 :
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 1 1)).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rej_ntt_z_1_2 :
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 1 2)).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rej_ntt_z_1_3 :
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 1 3)).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rej_ntt_z_1_4 :
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 1 4)).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rej_ntt_z_1_5 :
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 1 5)).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rej_ntt_z_1_6 :
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 1 6)).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rej_ntt_z_2_0 :
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 2 0)).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rej_ntt_z_2_1 :
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 2 1)).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rej_ntt_z_2_2 :
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 2 2)).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rej_ntt_z_2_3 :
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 2 3)).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rej_ntt_z_2_4 :
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 2 4)).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rej_ntt_z_2_5 :
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 2 5)).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rej_ntt_z_2_6 :
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 2 6)).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rej_ntt_z_3_0 :
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 3 0)).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rej_ntt_z_3_1 :
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 3 1)).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rej_ntt_z_3_2 :
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 3 2)).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rej_ntt_z_3_3 :
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 3 3)).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rej_ntt_z_3_4 :
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 3 4)).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rej_ntt_z_3_5 :
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 3 5)).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rej_ntt_z_3_6 :
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 3 6)).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rej_ntt_z_4_0 :
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 4 0)).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rej_ntt_z_4_1 :
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 4 1)).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rej_ntt_z_4_2 :
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 4 2)).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rej_ntt_z_4_3 :
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 4 3)).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rej_ntt_z_4_4 :
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 4 4)).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rej_ntt_z_4_5 :
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 4 5)).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rej_ntt_z_4_6 :
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 4 6)).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rej_ntt_z_5_0 :
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 5 0)).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rej_ntt_z_5_1 :
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 5 1)).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rej_ntt_z_5_2 :
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 5 2)).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rej_ntt_z_5_3 :
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 5 3)).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rej_ntt_z_5_4 :
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 5 4)).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rej_ntt_z_5_5 :
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 5 5)).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rej_ntt_z_5_6 :
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 5 6)).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rej_ntt_z_6_0 :
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 6 0)).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rej_ntt_z_6_1 :
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 6 1)).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rej_ntt_z_6_2 :
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 6 2)).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rej_ntt_z_6_3 :
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 6 3)).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rej_ntt_z_6_4 :
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 6 4)).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rej_ntt_z_6_5 :
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 6 5)).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rej_ntt_z_6_6 :
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 6 6)).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rej_ntt_z_7_0 :
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 7 0)).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rej_ntt_z_7_1 :
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 7 1)).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rej_ntt_z_7_2 :
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 7 2)).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rej_ntt_z_7_3 :
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 7 3)).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rej_ntt_z_7_4 :
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 7 4)).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rej_ntt_z_7_5 :
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 7 5)).isSome = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rej_ntt_z_7_6 :
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 7 6)).isSome = true := by decide +kernel

theorem rej_ntt_zero_row_0 : ∀ s, s < 7 →
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 0 s)).isSome = true := by
  intro s hs
  match s, hs with
  | 0, _ => exact rej_ntt_z_0_0
  | 1, _ => exact rej_ntt_z_0_1
  | 2, _ => exact rej_ntt_z_0_2
  | 3, _ => exact rej_ntt_z_0_3
  | 4, _ => exact rej_ntt_z_0_4
  | 5, _ => exact rej_ntt_z_0_5
  | 6, _ => exact rej_ntt_z_0_6
  | s + 7, h => exact absurd h (by omega)

theorem rej_ntt_zero_row_1 : ∀ s, s < 7 →
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 1 s)).isSome = true := by
  intro s hs
  match s, hs with
  | 0, _ => exact rej_ntt_z_1_0
  | 1, _ => exact rej_ntt_z_1_1
  | 2, _ => exact rej_ntt_z_1_2
  | 3, _ => exact rej_ntt_z_1_3
  | 4, _ => exact rej_ntt_z_1_4
  | 5, _ => exact rej_ntt_z_1_5
  | 6, _ => exact rej_ntt_z_1_6
  | s + 7, h => exact absurd h (by omega)

theorem rej_ntt_zero_row_2 : ∀ s, s < 7 →
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 2 s)).isSome = true := by
  intro s hs
  match s, hs with
  | 0, _ => exact rej_ntt_z_2_0
  | 1, _ => exact rej_ntt_z_2_1
  | 2, _ => exact rej_ntt_z_2_2
  | 3, _ => exact rej_ntt_z_2_3
  | 4, _ => exact rej_ntt_z_2_4
  | 5, _ => exact rej_ntt_z_2_5
  | 6, _ => exact rej_ntt_z_2_6
  | s + 7, h => exact absurd h (by omega)

theorem rej_ntt_zero_row_3 : ∀ s, s < 7 →
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 3 s)).isSome = true := by
  intro s hs
  match s, hs with
  | 0, _ => exact rej_ntt_z_3_0
  | 1, _ => exact rej_ntt_z_3_1
  | 2, _ => exact rej_ntt_z_3_2
  | 3, _ => exact rej_ntt_z_3_3
  | 4, _ => exact rej_ntt_z_3_4
  | 5, _ => exact rej_ntt_z_3_5
  | 6, _ => exact rej_ntt_z_3_6
  | s + 7, h => exact absurd h (by omega)

theorem rej_ntt_zero_row_4 : ∀ s, s < 7 →
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 4 s)).isSome = true := by
  intro s hs
  match s, hs with
  | 0, _ => exact rej_ntt_z_4_0
  | 1, _ => exact rej_ntt_z_4_1
  | 2, _ => exact rej_ntt_z_4_2
  | 3, _ => exact rej_ntt_z_4_3
  | 4, _ => exact rej_ntt_z_4_4
  | 5, _ => exact rej_ntt_z_4_5
  | 6, _ => exact rej_ntt_z_4_6
  | s + 7, h => exact absurd h (by omega)

theorem rej_ntt_zero_row_5 : ∀ s, s < 7 →
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 5 s)).isSome = true := by
  intro s hs
  match s, hs with
  | 0, _ => exact rej_ntt_z_5_0
  | 1, _ => exact rej_ntt_z_5_1
  | 2, _ => exact rej_ntt_z_5_2
  | 3, _ => exact rej_ntt_z_5_3
  | 4, _ => exact rej_ntt_z_5_4
  | 5, _ => exact rej_ntt_z_5_5
  | 6, _ => exact rej_ntt_z_5_6
  | s + 7, h => exact absurd h (by omega)

theorem rej_ntt_zero_row_6 : ∀ s, s < 7 →
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 6 s)).isSome = true := by
  intro s hs
  match s, hs with
  | 0, _ => exact rej_ntt_z_6_0
  | 1, _ => exact rej_ntt_z_6_1
  | 2, _ => exact rej_ntt_z_6_2
  | 3, _ => exact rej_ntt_z_6_3
  | 4, _ => exact rej_ntt_z_6_4
  | 5, _ => exact rej_ntt_z_6_5
  | 6, _ => exact rej_ntt_z_6_6
  | s + 7, h => exact absurd h (by omega)

theorem rej_ntt_zero_row_7 : ∀ s, s < 7 →
    (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) 7 s)).isSome = true := by
  intro s hs
  match s, hs with
  | 0, _ => exact rej_ntt_z_7_0
  | 1, _ => exact rej_ntt_z_7_1
  | 2, _ => exact rej_ntt_z_7_2
  | 3, _ => exact rej_ntt_z_7_3
  | 4, _ => exact rej_ntt_z_7_4
  | 5, _ => exact rej_ntt_z_7_5
  | 6, _ => exact rej_ntt_z_7_6
  | s + 7, h => exact absurd h (by omega)

/-- All `k · ℓ` `RejNTTPoly` calls of `ExpandA` on the all-zero seed terminate within fuel 512, for `k ≤ 8`, `ℓ ≤ 7`. -/
theorem rej_ntt_zero_all (p : Spec.Params) (hk : p.k ≤ 8) (hl : p.ℓ ≤ 7) :
    ∀ r, r < p.k → ∀ s, s < p.ℓ →
      (Spec.RejNTTPoly 512 (SampleA.pSeed (List.replicate 32 0) r s)).isSome = true := by
  intro r hr s hs
  have hr8 : r < 8 := by omega
  match r, hr8 with
  | 0, _ => exact rej_ntt_zero_row_0 s (by omega)
  | 1, _ => exact rej_ntt_zero_row_1 s (by omega)
  | 2, _ => exact rej_ntt_zero_row_2 s (by omega)
  | 3, _ => exact rej_ntt_zero_row_3 s (by omega)
  | 4, _ => exact rej_ntt_zero_row_4 s (by omega)
  | 5, _ => exact rej_ntt_zero_row_5 s (by omega)
  | 6, _ => exact rej_ntt_zero_row_6 s (by omega)
  | 7, _ => exact rej_ntt_zero_row_7 s (by omega)
  | r + 8, h => exact absurd h (by omega)

theorem expandA_zero (p : Spec.Params) (hk : p.k ≤ 8) (hl : p.ℓ ≤ 7) :
    ∃ A, Spec.ExpandA p 512 (List.replicate 32 0) = some A :=
  Option.isSome_iff_exists.mp (SampleA.expandA_isSome _ _ _ (rej_ntt_zero_all p hk hl))

theorem verifying_key_44_ok : ∃ (pk : Array U8 1312#usize) (vk : _), api.verifying_key_44 pk = ok vk := by
  have hρ : (Spec.pkDecode Spec.ML_DSA_44 (bytesA (Array.repeat 1312#usize 0#u8))).1 = List.replicate 32 0 := by
    rw [bytesA_repeat_zero]; decide +kernel
  obtain ⟨A, hA⟩ := expandA_zero Spec.ML_DSA_44 (by decide +kernel) (by decide +kernel)
  rw [← hρ] at hA
  cases hv : api.verifying_key_44 (Array.repeat 1312#usize 0#u8) with
  | ok vk => exact ⟨_, vk, hv⟩
  | fail e => exact absurd hv (verifying_key_44_not_fail _ e)
  | div => exact absurd hA ((verifying_key_44_div_iff _).1 hv 512 A)

theorem signing_key_44_ok : ∃ (sk : Array U8 2560#usize) (ssk : _), api.signing_key_44 sk = ok ssk := by
  have hρ : (Spec.skDecode Spec.ML_DSA_44 (bytesA (Array.repeat 2560#usize 0#u8))).1 = List.replicate 32 0 := by
    rw [bytesA_repeat_zero]; decide +kernel
  obtain ⟨A, hA⟩ := expandA_zero Spec.ML_DSA_44 (by decide +kernel) (by decide +kernel)
  rw [← hρ] at hA
  cases hv : api.signing_key_44 (Array.repeat 2560#usize 0#u8) with
  | ok ssk => exact ⟨_, ssk, hv⟩
  | fail e => exact absurd hv (signing_key_44_not_fail _ e)
  | div => exact absurd hA ((signing_key_44_div_iff _).1 hv 512 A)

theorem verifying_key_65_ok : ∃ (pk : Array U8 1952#usize) (vk : _), api.verifying_key_65 pk = ok vk := by
  have hρ : (Spec.pkDecode Spec.ML_DSA_65 (bytesA (Array.repeat 1952#usize 0#u8))).1 = List.replicate 32 0 := by
    rw [bytesA_repeat_zero]; decide +kernel
  obtain ⟨A, hA⟩ := expandA_zero Spec.ML_DSA_65 (by decide +kernel) (by decide +kernel)
  rw [← hρ] at hA
  cases hv : api.verifying_key_65 (Array.repeat 1952#usize 0#u8) with
  | ok vk => exact ⟨_, vk, hv⟩
  | fail e => exact absurd hv (verifying_key_65_not_fail _ e)
  | div => exact absurd hA ((verifying_key_65_div_iff _).1 hv 512 A)

theorem signing_key_65_ok : ∃ (sk : Array U8 4032#usize) (ssk : _), api.signing_key_65 sk = ok ssk := by
  have hρ : (Spec.skDecode Spec.ML_DSA_65 (bytesA (Array.repeat 4032#usize 0#u8))).1 = List.replicate 32 0 := by
    rw [bytesA_repeat_zero]; decide +kernel
  obtain ⟨A, hA⟩ := expandA_zero Spec.ML_DSA_65 (by decide +kernel) (by decide +kernel)
  rw [← hρ] at hA
  cases hv : api.signing_key_65 (Array.repeat 4032#usize 0#u8) with
  | ok ssk => exact ⟨_, ssk, hv⟩
  | fail e => exact absurd hv (signing_key_65_not_fail _ e)
  | div => exact absurd hA ((signing_key_65_div_iff _).1 hv 512 A)

theorem verifying_key_87_ok : ∃ (pk : Array U8 2592#usize) (vk : _), api.verifying_key_87 pk = ok vk := by
  have hρ : (Spec.pkDecode Spec.ML_DSA_87 (bytesA (Array.repeat 2592#usize 0#u8))).1 = List.replicate 32 0 := by
    rw [bytesA_repeat_zero]; decide +kernel
  obtain ⟨A, hA⟩ := expandA_zero Spec.ML_DSA_87 (by decide +kernel) (by decide +kernel)
  rw [← hρ] at hA
  cases hv : api.verifying_key_87 (Array.repeat 2592#usize 0#u8) with
  | ok vk => exact ⟨_, vk, hv⟩
  | fail e => exact absurd hv (verifying_key_87_not_fail _ e)
  | div => exact absurd hA ((verifying_key_87_div_iff _).1 hv 512 A)

theorem signing_key_87_ok : ∃ (sk : Array U8 4896#usize) (ssk : _), api.signing_key_87 sk = ok ssk := by
  have hρ : (Spec.skDecode Spec.ML_DSA_87 (bytesA (Array.repeat 4896#usize 0#u8))).1 = List.replicate 32 0 := by
    rw [bytesA_repeat_zero]; decide +kernel
  obtain ⟨A, hA⟩ := expandA_zero Spec.ML_DSA_87 (by decide +kernel) (by decide +kernel)
  rw [← hρ] at hA
  cases hv : api.signing_key_87 (Array.repeat 4896#usize 0#u8) with
  | ok ssk => exact ⟨_, ssk, hv⟩
  | fail e => exact absurd hv (signing_key_87_not_fail _ e)
  | div => exact absurd hA ((signing_key_87_div_iff _).1 hv 512 A)

end Proofs.Vacuity

#print axioms Proofs.Vacuity.verifying_key_44_ok
#print axioms Proofs.Vacuity.signing_key_44_ok
#print axioms Proofs.Vacuity.verifying_key_65_ok
#print axioms Proofs.Vacuity.signing_key_65_ok
#print axioms Proofs.Vacuity.verifying_key_87_ok
#print axioms Proofs.Vacuity.signing_key_87_ok
