import ProofsZ.Eq.Gen2

/-!
# Hand-written layer 3 of the zeroize build

The definitions the `zeroize` feature changes whose callees are in Gen2 or Man2 (see Man1 for what the theorems say).
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
-- `simp` usually closes the goal itself; the `all_goals rfl` after it is for the goals it leaves.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std RustM ProofsZ

theorem ZEq.sign.sign_prepared_internal :
    @ImplZ.sign.sign_prepared_internal = @Impl.sign.sign_prepared_internal := by
  funext K L p ps m_prefix m rnd sig
  unfold ImplZ.sign.sign_prepared_internal Impl.sign.sign_prepared_internal
  rewrite [ZEq.keccak.Shake.shake256, ZEq.keccak.Shake.absorb, ZEq.keccak.Shake.finalize, ZEq.keccak.Shake.squeeze,
    ZEq.sign.sign_prepared_internal_loop]
  simp only [ImplZ.keccak.Shake.wipe, bind_tc_ok]
  all_goals rfl
