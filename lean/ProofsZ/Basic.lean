import Aeneas

/-!
# Tools for comparing the two builds

`loop_sim`: two `loop`s whose bodies take the same steps (related states, results related by a function, the same
failures, divergence together) compute the same thing, on every input, divergent and failing runs included. It is proved
by partial-fixpoint induction on each side (`loop.fixpoint_induct`, in the flat order of `RustM`), not by a termination measure, so it covers the
loops of the rejection samplers, which need not terminate.

`eq_of_spec`: a total-correctness spec whose postcondition is an equation gives the equation.
-/

open Aeneas Aeneas.Std RustM

namespace ProofsZ

/-- One step of two loop bodies: both continue (with states related by `R`), both stop (the second result is `g` of the
first), both fail with the same error, or both diverge. -/
def StepRel {α α' β β' : Type} (R : α → α' → Prop) (g : β → β') :
    RustM (ControlFlow α β) → RustM (ControlFlow α' β') → Prop
  | ok (.cont x), ok (.cont x') => R x x'
  | ok (.done y), ok (.done y') => y' = g y
  | fail e, fail e' => e = e'
  | div, div => True
  | _, _ => False

theorem map_div {β β' : Type} (g : β → β') : (do let r ← (div : RustM β); ok (g r)) = (div : RustM β') := rfl

/-- One unfolding of `loop`. -/
theorem loop_unfold {α β : Type} (body : α → RustM (ControlFlow α β)) (x : α) :
    loop body x = (match body x with
      | ok (.cont y) => loop body y
      | ok (.done y) => ok y
      | fail e => fail e
      | div => div) := by
  rw [loop.eq_1]
  cases body x with
  | ok r => cases r <;> rfl
  | fail e => rfl
  | div => rfl

/-- Two loops that take the same steps compute the same result: `loop body' x'` is `g` of `loop body x` whenever the
start states are related. -/
theorem loop_sim {α α' β β' : Type} (body : α → RustM (ControlFlow α β)) (body' : α' → RustM (ControlFlow α' β'))
    (R : α → α' → Prop) (g : β → β') (h : ∀ x x', R x x' → StepRel R g (body x) (body' x')) :
    ∀ x x', R x x' → loop body' x' = (do let r ← loop body x; ok (g r)) := by
  -- Direction 1: every approximant of `loop body`, mapped by g, is below `loop body'` (equal to it, or ⊥).
  have d1 := loop.fixpoint_induct body
    (fun f => ∀ x, ∀ x', R x x' →
      (do let r ← f x; ok (g r)) = div ∨ (do let r ← f x; ok (g r)) = loop body' x')
    (by
      apply Lean.Order.admissible_pi
      intro y
      apply Lean.Order.admissible_pi
      intro y'
      apply Lean.Order.admissible_pi
      intro _
      apply Lean.Order.admissible_apply (β := fun _ => RustM β)
        (P := fun _ r => (do let r ← r; ok (g r)) = div ∨ (do let r ← r; ok (g r)) = loop body' y') y
      exact Lean.Order.admissible_flatOrder _ (Or.inl rfl))
    (by
      intro f IH y y' hR
      have hs := h y y' hR
      dsimp only
      rw [loop_unfold body' y']
      generalize body y = b at hs ⊢
      generalize body' y' = b' at hs ⊢
      cases b with
      | ok r =>
        cases r with
        | cont z =>
          cases b' with
          | ok r' =>
            cases r' with
            | cont z' => exact IH z z' hs
            | done w' => simp only [StepRel] at hs
          | fail e' => simp only [StepRel] at hs
          | div => simp only [StepRel] at hs
        | done w =>
          cases b' with
          | ok r' =>
            cases r' with
            | cont z' => simp only [StepRel] at hs
            | done w' => right; simp only [StepRel] at hs; subst hs; rfl
          | fail e' => simp only [StepRel] at hs
          | div => simp only [StepRel] at hs
      | fail e =>
        cases b' with
        | ok r' => cases r' <;> simp only [StepRel] at hs
        | fail e' => right; simp only [StepRel] at hs; subst hs; rfl
        | div => simp only [StepRel] at hs
      | div => left; rfl)
  -- Direction 2: every approximant of `loop body'` is below `g` of `loop body`.
  have d2 := loop.fixpoint_induct body'
    (fun f => ∀ x', ∀ x, R x x' →
      f x' = div ∨ f x' = (do let r ← loop body x; ok (g r)))
    (by
      apply Lean.Order.admissible_pi
      intro y'
      apply Lean.Order.admissible_pi
      intro y
      apply Lean.Order.admissible_pi
      intro _
      apply Lean.Order.admissible_apply (β := fun _ => RustM β')
        (P := fun _ r => r = div ∨ r = (do let r ← loop body y; ok (g r))) y'
      exact Lean.Order.admissible_flatOrder _ (Or.inl rfl))
    (by
      intro f IH y' y hR
      have hs := h y y' hR
      dsimp only
      rw [loop_unfold body y]
      generalize body y = b at hs ⊢
      generalize body' y' = b' at hs ⊢
      cases b' with
      | ok r' =>
        cases r' with
        | cont z' =>
          cases b with
          | ok r =>
            cases r with
            | cont z => exact IH z' z hs
            | done w => simp only [StepRel] at hs
          | fail e => simp only [StepRel] at hs
          | div => simp only [StepRel] at hs
        | done w' =>
          cases b with
          | ok r =>
            cases r with
            | cont z => simp only [StepRel] at hs
            | done w => right; simp only [StepRel] at hs; subst hs; rfl
          | fail e => simp only [StepRel] at hs
          | div => simp only [StepRel] at hs
      | fail e' =>
        cases b with
        | ok r => cases r <;> simp only [StepRel] at hs
        | fail e => right; simp only [StepRel] at hs; subst hs; rfl
        | div => simp only [StepRel] at hs
      | div => left; rfl)
  intro x x' hR
  have h1 := d1 x x' hR
  have h2 := d2 x' x hR
  rcases h1 with h1 | h1
  · rcases h2 with h2 | h2
    · rw [h1, h2]
    · exact h2
  · exact h1.symm

/-- `loop_sim` with equal states: two loops whose bodies agree up to `g` on the stop value. -/
theorem loop_map_done {α β β' : Type} (body : α → RustM (ControlFlow α β)) (body' : α → RustM (ControlFlow α β'))
    (g : β → β') (h : ∀ x, StepRel (fun a b => a = b) g (body x) (body' x)) (x : α) :
    loop body' x = (do let r ← loop body x; ok (g r)) :=
  loop_sim body body' (fun a b => a = b) g (fun a b hab => by subst hab; exact h a) x x rfl

theorem eq_of_spec {α : Type} {m : RustM α} {v : α} (h : m ⦃ r => r = v ⦄) : m = ok v := by
  cases m with
  | ok x => simp only [WP.spec_ok] at h; rw [h]
  | fail e => simp only [WP.spec_fail] at h
  | div => simp only [WP.spec_div] at h

/-- An array whose every entry is `v` is `Array.repeat n v`. -/
theorem eq_repeat {α : Type} {n : Usize} (x : Array α n) (v : α)
    (h : ∀ k, k < n.val → x.val[k]? = some v) : x = Array.repeat n v := by
  apply Subtype.ext
  rw [Array.repeat_val]
  apply List.ext_getElem?
  intro k
  rw [List.getElem?_replicate]
  by_cases hk : k < n.val
  · rw [if_pos hk, h k hk]
  · rw [if_neg hk]
    have : x.val.length = n.val := x.property
    exact List.getElem?_eq_none (by omega)

/-- The entries below `i + 1` of `x.set i v` are `v` if those below `i` of `x` are. -/
theorem set_prefix {α : Type} {n : Usize} (x : Array α n) (i : Usize) (v : α) (hi : i.val < n.val)
    (h : ∀ k, k < i.val → x.val[k]? = some v) : ∀ k, k < i.val + 1 → (x.set i v).val[k]? = some v := by
  intro k hk
  rw [Array.set_val_eq, List.getElem?_set]
  have hl : x.val.length = n.val := x.property
  by_cases e : i.val = k
  · rw [if_pos e, if_pos (by omega)]
  · rw [if_neg e]
    exact h k (by omega)

/-! Array accesses whose index is in bounds (`v[i]? = some a`) or out of bounds (`v[i]? = none`). -/

theorem index_some {α : Type} {n : Usize} (v : Array α n) (i : Usize) (h : i.val < n.val) : ∃ a, v[i]? = some a := by
  rw [Array.getElem?_Usize_eq]
  have : v.val.length = n.val := v.property
  exact ⟨_, List.getElem?_eq_getElem (by omega)⟩

theorem index_none {α : Type} {n : Usize} (v : Array α n) (i : Usize) (h : ¬ i.val < n.val) : v[i]? = none := by
  rw [Array.getElem?_Usize_eq]
  have : v.val.length = n.val := v.property
  exact List.getElem?_eq_none (by omega)

theorem index_usize_of {α : Type} {n : Usize} {v : Array α n} {i : Usize} {a : α} (h : v[i]? = some a) :
    Array.index_usize v i = ok a := by
  unfold Array.index_usize; rw [h]

theorem index_usize_none {α : Type} {n : Usize} {v : Array α n} {i : Usize} (h : v[i]? = none) :
    Array.index_usize v i = fail .panic := by
  unfold Array.index_usize; rw [h]

theorem update_of {α : Type} {n : Usize} {v : Array α n} {i : Usize} {a : α} (h : v[i]? = some a) (x : α) :
    Array.update v i x = ok (v.set i x) := by
  unfold Array.update; rw [h]; rfl

theorem index_mut_of {α : Type} {n : Usize} {v : Array α n} {i : Usize} {a : α} (h : v[i]? = some a) :
    Array.index_mut_usize v i = ok (a, fun x => v.set i x) := by
  unfold Array.index_mut_usize; rw [index_usize_of h]; rfl

/-- `do let x ← m; ok x` is `m`. -/
theorem bind_ok_r {α : Type} (m : RustM α) : (do let x ← m; ok x) = m := by
  cases m <;> rfl

theorem set_self {α : Type} {n : Usize} (v : Array α n) (i : Usize) (x : α) (h : i.val < n.val) :
    (v.set i x)[i]? = some x := by
  rw [Array.getElem?_Usize_eq, Array.set_val_eq]
  have : v.val.length = n.val := v.property
  exact List.getElem?_set_self (by omega)

theorem set_set {α : Type} {n : Usize} (v : Array α n) (i : Usize) (x y : α) : (v.set i x).set i y = v.set i y := by
  apply Subtype.ext
  simp only [Array.set_val_eq, List.set_set]

/-! Two loop bodies that run the same steps and differ only in the value they stop with (the zeroize build's loops also
return the state they leave behind, for the wipe after the loop): `StepRel` goals, closed by `steprel`. -/

theorem StepRel.bind {α α' β β' γ : Type} {R : α → α' → Prop} {g : β → β'} (m : RustM γ)
    {f : γ → RustM (ControlFlow α β)} {f' : γ → RustM (ControlFlow α' β')} (h : ∀ v, StepRel R g (f v) (f' v)) :
    StepRel R g (m >>= f) (m >>= f') := by
  cases m with
  | ok v => simpa only [bind_tc_ok] using h v
  | fail e => simp only [bind_tc_fail, StepRel]
  | div => simp only [bind_tc_div, StepRel]

theorem StepRel.bind2 {α α' β β' γ δ : Type} {R : α → α' → Prop} {g : β → β'} (m : RustM (γ × δ))
    {f : γ × δ → RustM (ControlFlow α β)} {f' : γ × δ → RustM (ControlFlow α' β')}
    (h : ∀ a b, StepRel R g (f (a, b)) (f' (a, b))) : StepRel R g (m >>= f) (m >>= f') :=
  StepRel.bind m (fun ⟨a, b⟩ => h a b)

theorem StepRel.bind3 {α α' β β' γ δ ε : Type} {R : α → α' → Prop} {g : β → β'} (m : RustM (γ × δ × ε))
    {f : γ × δ × ε → RustM (ControlFlow α β)} {f' : γ × δ × ε → RustM (ControlFlow α' β')}
    (h : ∀ a b c, StepRel R g (f (a, b, c)) (f' (a, b, c))) : StepRel R g (m >>= f) (m >>= f') :=
  StepRel.bind m (fun ⟨a, b, c⟩ => h a b c)

theorem StepRel.bind4 {α α' β β' γ δ ε ζ : Type} {R : α → α' → Prop} {g : β → β'} (m : RustM (γ × δ × ε × ζ))
    {f : γ × δ × ε × ζ → RustM (ControlFlow α β)} {f' : γ × δ × ε × ζ → RustM (ControlFlow α' β')}
    (h : ∀ a b c d, StepRel R g (f (a, b, c, d)) (f' (a, b, c, d))) : StepRel R g (m >>= f) (m >>= f') :=
  StepRel.bind m (fun ⟨a, b, c, d⟩ => h a b c d)

theorem StepRel.ite {α α' β β' : Type} {R : α → α' → Prop} {g : β → β'} {c : Prop} [Decidable c]
    {a b : RustM (ControlFlow α β)} {a' b' : RustM (ControlFlow α' β')}
    (h1 : c → StepRel R g a a') (h2 : ¬ c → StepRel R g b b') :
    StepRel R g (if c then a else b) (if c then a' else b') := by
  by_cases hc : c
  · simp only [if_pos hc]; exact h1 hc
  · simp only [if_neg hc]; exact h2 hc

theorem StepRel.cont {α α' β β' : Type} {R : α → α' → Prop} {g : β → β'} {x : α} {x' : α'} (h : R x x') :
    StepRel R g (ok (.cont x)) (ok (.cont x')) := h

theorem StepRel.done {α α' β β' : Type} {R : α → α' → Prop} {g : β → β'} {y : β} {y' : β'} (h : y' = g y) :
    StepRel R g (ok (.done y) : RustM (ControlFlow α β)) (ok (.done y')) := h

theorem StepRel.fail {α α' β β' : Type} {R : α → α' → Prop} {g : β → β'} (e : Error) :
    StepRel R g (fail e : RustM (ControlFlow α β)) (fail e : RustM (ControlFlow α' β')) := rfl

/-- Close a `StepRel (· = ·) g body body'` goal whose two sides are the same program up to the stop values: walk both
in step (binds, `if`s, `match`es on the same value) down to `cont`/`done`/`fail` leaves. -/
syntax "steprel" : tactic
macro_rules
  | `(tactic| steprel) => `(tactic| repeat' (first
      | exact StepRel.cont rfl
      | exact StepRel.done rfl
      | exact StepRel.fail _
      | (apply StepRel.bind4; intro _ _ _ _; try dsimp only)
      | (apply StepRel.bind3; intro _ _ _; try dsimp only)
      | (apply StepRel.bind2; intro _ _; try dsimp only)
      | (apply StepRel.bind; intro _; try dsimp only)
      | (apply StepRel.ite <;> intro _)
      | (split <;> (try subst_vars) <;> (try dsimp only))))

/-- Bind with the same first step and pointwise equal continuations. -/
theorem bind_congr_r {α β : Type} (m : RustM α) {f f' : α → RustM β} (h : ∀ x, f x = f' x) :
    m >>= f = m >>= f' := by
  rw [funext h]

open Lean Meta Elab Tactic in
/-- Rewrite every function of the zeroize build in the goal that has a congruence theorem `ZEq.f : @ImplZ.f = @Impl.g`
by it (no `rfl` at the end). -/
elab "zeq_rw" : tactic => do
  let ty ← instantiateMVars (← getMainTarget)
  let env ← getEnv
  for c in ty.getUsedConstants do
    unless (`ImplZ).isPrefixOf c do continue
    let thm := `ZEq ++ c.replacePrefix `ImplZ .anonymous
    let some ci := env.find? thm | continue
    let some (_, .const z _, _) := ci.type.eq? | continue
    unless z == c do continue
    let goal ← getMainGoal
    let r ← goal.rewrite (← goal.getType) (mkConst thm)
    let g' ← goal.replaceTargetEq r.eNew r.eqProof
    replaceMainGoal (g' :: r.mvarIds)

end ProofsZ
