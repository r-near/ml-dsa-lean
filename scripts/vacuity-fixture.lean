
/- Fixture declarations for the self-test of scripts/vacuity-gate.sh. scripts/vacuity-audit.sh appends this file to the
   generated driver (VACUITY_EXTRA_DECLS) after the VacuityAudit namespace; it is never part of a build. Each one is
   trivially true, so the conclusion probes must flag it, and the gate must fail on it, since it is not allowlisted. -/
namespace VacuityFixture

/-- The conclusion is the hypothesis (the probes raise `defeqHyp` and `closesTrivial`). -/
theorem trivial_hyp (n : Nat) (h : n < 5) : n < 5 := h

/-- The conclusion is `True` (`isTrue`). -/
theorem trivial_true (n : Nat) (_h : n < 5) : True := True.intro

end VacuityFixture
