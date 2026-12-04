/-- `zeroize_pf% Proofs.T`: the proof of `zeroize_stmt% Proofs.T` from `Proofs.T` (elaborated against the whole statement:
no implicit lambda is introduced for its leading implicit arguments). -/
macro "zeroize_pf% " id:ident : term => `(no_implicit_lambda% (zeroize_pf_core% $id))
