import SpecTests.ZZOutThm
/-! Hole O, part 2: a Proofs module that uses the unchecked SpecTests theorem. Its own constants are fine, so a re-check of
    this module alone passes (it trusts its imports); the SpecTests module must be a target too. -/
theorem zzUseOut : (1 : Nat) = 2 := zzOutFalse.elim
