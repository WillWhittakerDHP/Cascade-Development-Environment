import CascadeMemory.Organization.Occupancy.OperationClasses

/-!
# When overwriting operation classes compose

An overwrite letter reads nothing: on each role and each constituent it keeps what is there or writes a constant.
With at least two constituents and two conditions, different letters act differently (`Overwrite.act_inj`).
Two configurations that agree at role level after every word of one class and after every word of another can
still be separated by a mixed word (`Examples.overwrite_separates`).  `fut_overwrite_comp_iff` gives the exact
condition on the letters for this not to happen.  Letters that write at most one constituent's condition always
satisfy it, so any two classes of constituent repairs and installations compose (`fut_rep_ins_classes`).  Under
evicting occupancy installations read, and the class of all repairs still composes with that of all installations
(`Replacement.Evicting.fut_reps_inss_iff`).  The criterion concerns role-level observation; for an
arbitrary observation there is the criterion on the equivalences, `Cascade.Observation.Retention.fut_union_iff`.
-/

set_option autoImplicit false

namespace Cascade.Organization.Occupancy.OperationClasses

open Replacement
open Withdrawal.Ledgers

variable {R K V A B : Type}

/-- The occupants and the conditions a letter writes; `none` keeps what is there. -/
abbrev Overwrite (R K V : Type) := (R → Option K) × (K → Option V)

def Overwrite.act (a : Overwrite R K V) (σ : Config R K V) : Config R K V :=
  ⟨fun r => (a.1 r).getD (σ.occ r), fun k => (a.2 k).getD (σ.cond k)⟩

theorem Overwrite.act_inj [Nontrivial K] [Nontrivial V] (a b : Overwrite R K V) :
    a.act = b.act ↔ a = b := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  obtain ⟨k₀⟩ := (inferInstance : Nonempty K)
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  refine Prod.ext (funext fun r => option_eq_of_getD_eq fun k => ?_) (funext fun k => option_eq_of_getD_eq fun v => ?_)
  · exact congrFun (congrArg Config.occ (congrFun h ⟨fun _ => k, fun _ => v₀⟩)) r
  · exact congrFun (congrArg Config.cond (congrFun h ⟨fun _ => k₀, fun _ => v⟩)) k

/-- Every letter that leaves the occupant of `r` alone writes the same at `p` as at `p'`. -/
def Alike (f : A → Overwrite R K V) (r : R) (p p' : K) : Prop :=
  ∀ i, (f i).1 r = none → (f i).2 p = (f i).2 p'

/-- Every letter that leaves the occupant of `r` alone writes at `p` and at `p'` nothing but `v`. -/
def Only (f : A → Overwrite R K V) (r : R) (p p' : K) (v : V) : Prop :=
  ∀ i, (f i).1 r = none → ∀ u, (f i).2 p = some u ∨ (f i).2 p' = some u → u = v

theorem fut_overwrite_iff (f : A → Overwrite R K V) (σ σ' : Config R K V) :
    Fut (fun i => (f i).act) σ σ' ↔ roleState σ = roleState σ' ∧
      (∀ i r k, (f i).1 r = some k → (f i).2 k = none → σ.cond k = σ'.cond k) ∧
      ∀ r, Alike f r (σ.occ r) (σ'.occ r) ∨ Only f r (σ.occ r) (σ'.occ r) (roleState σ r) := by
  constructor
  · intro h
    refine ⟨h [] (by simp), fun i r k hr hk => ?_, fun r => ?_⟩
    · simpa [EntryLedger.runOps, Overwrite.act, roleState, hr, hk] using congrFun (h [i] (by simp)) r
    · by_contra hn
      simp only [Alike, Only, not_or, not_forall] at hn
      obtain ⟨⟨i, hi, hne⟩, j, hj, u, hu, huv⟩ := hn
      have h0 := congrFun (h [] (by simp)) r
      have h1 := congrFun (h [i] (by simp)) r
      have h2 := congrFun (h [j] (by simp)) r
      have h3 := congrFun (h [j, i] (by simp)) r
      simp only [EntryLedger.runOps, Overwrite.act, roleState, List.foldl, Function.comp_apply, hi, hj,
        Option.getD_none] at h0 h1 h2 h3 huv
      generalize (f i).2 (σ.occ r) = x, (f i).2 (σ'.occ r) = x' at *
      cases x <;> cases x' <;> grind
  · refine EntryLedger.le_fut (fun σ σ' => roleState σ = roleState σ' ∧
      (∀ i r k, (f i).1 r = some k → (f i).2 k = none → σ.cond k = σ'.cond k) ∧
      ∀ r, Alike f r (σ.occ r) (σ'.occ r) ∨ Only f r (σ.occ r) (σ'.occ r) (roleState σ r))
      (fun _ _ h => h.1) ?_
    rintro σ σ' i _ ⟨h₀, h₁, h₂⟩
    have h₀' := fun r => congrFun h₀ r
    simp only [roleState, Function.comp_apply] at h₀'
    refine ⟨funext fun r => ?_, fun j r k hr hk => ?_, fun r => ?_⟩
    · rcases hr : (f i).1 r with _ | k
      · have := h₀' r
        have h₃ := (h₂ r).imp (· i hr) (· i hr)
        simp only [Overwrite.act, roleState, Function.comp_apply, hr, Option.getD_none] at h₃ ⊢
        rcases h₃ with this | this
        · rw [this, h₀']
        · generalize (f i).2 (σ.occ r) = x, (f i).2 (σ'.occ r) = x' at *
          cases x <;> cases x' <;> grind
      · rcases hk : (f i).2 k with _ | v <;> simp [Overwrite.act, roleState, hr, hk]
        exact h₁ i r k hr hk
    · simp [Overwrite.act, h₁ j r k hr hk]
    · rcases hr : (f i).1 r with _ | k
      · refine (h₂ r).imp (fun h => by simpa [Overwrite.act, hr] using h) fun h => ?_
        have : ∀ u, _ → u = σ.cond (σ.occ r) := h i hr
        simp only [Only, Overwrite.act, roleState, Function.comp_apply, hr, Option.getD_none] at h ⊢
        generalize (f i).2 (σ.occ r) = x at *
        cases x <;> grind
      · exact .inl fun j _ => by simp [Overwrite.act, hr]

theorem fut_overwrite_comp_iff (f : A → Overwrite R K V) (g : B → Overwrite R K V) :
    (∀ σ σ', Fut (fun i => (f i).act) σ σ' → Fut (fun i => (g i).act) σ σ' →
        Fut (Sum.elim (fun i => (f i).act) fun i => (g i).act) σ σ') ↔
      ∀ r p p' v, Alike f r p p' ∨ Only f r p p' v → Alike g r p p' ∨ Only g r p p' v →
        (Alike f r p p' ∧ Alike g r p p') ∨ (Only f r p p' v ∧ Only g r p p' v) := by
  have e : (Sum.elim (fun i => (f i).act) fun i => (g i).act) = fun i => (Sum.elim f g i).act := by
    ext (i | i) <;> rfl
  simp only [e, fut_overwrite_iff]
  have hA : ∀ r p p', Alike (Sum.elim f g) r p p' ↔ Alike f r p p' ∧ Alike g r p p' := by
    simp [Alike]
  have hO : ∀ r p p' v, Only (Sum.elim f g) r p p' v ↔ Only f r p p' v ∧ Only g r p p' v := by
    simp [Only]
  simp only [hA, hO, Sum.forall, Sum.elim_inl, Sum.elim_inr]
  constructor
  · classical
    intro H r p p' v hf hg
    have key : ∀ {P : R → K → K → Prop}, P r p p' → (∀ r' k, P r' k k) →
        ∀ r', P r' p (Function.update (fun _ => p) r p' r') := by
      intro P h h' r'
      by_cases e : r' = r
      · subst e; simpa using h
      · simpa [e] using h' r' p
    have := H ⟨fun _ => p, fun _ => v⟩ ⟨Function.update (fun _ => p) r p', fun _ => v⟩
      ⟨rfl, fun _ _ _ _ _ => rfl, key (P := fun r k k' => _ ∨ Only f r k k' v) hf fun _ _ => .inl fun _ _ => rfl⟩
      ⟨rfl, fun _ _ _ _ _ => rfl, key (P := fun r k k' => _ ∨ Only g r k k' v) hg fun _ _ => .inl fun _ _ => rfl⟩
    simpa [roleState] using this.2.2 r
  · exact fun H σ σ' h h' => ⟨h.1, ⟨h.2.1, h'.2.1⟩, fun r => H _ _ _ _ (h.2.2 r) (h'.2.2 r)⟩

/- One letter writes `true` at both constituents, the other writes `false` at one of them. -/
theorem Examples.overwrite_separates :
    let f : Unit → Overwrite Unit Bool Bool := fun _ => (fun _ => none, fun _ => some true)
    let g : Unit → Overwrite Unit Bool Bool := fun _ => (fun _ => none, fun k => if k then some false else none)
    ¬ ∀ σ σ', Fut (fun i => (f i).act) σ σ' → Fut (fun i => (g i).act) σ σ' →
      Fut (Sum.elim (fun i => (f i).act) fun i => (g i).act) σ σ' := by
  intro f g
  rw [fut_overwrite_comp_iff]
  intro h
  simpa [f, g, Alike, Only] using h () false true false

theorem fut_rep_ins_classes [DecidableEq R] [DecidableEq K] (f : A → K × V ⊕ R × K) (g : B → K × V ⊕ R × K)
    (σ σ' : Config R K V) :
    Fut (Sum.elim (Sum.elim repAct insAct ∘ f) (Sum.elim repAct insAct ∘ g)) σ σ' ↔
      Fut (Sum.elim repAct insAct ∘ f) σ σ' ∧ Fut (Sum.elim repAct insAct ∘ g) σ σ' := by
  let m : K × V ⊕ R × K → Overwrite R K V :=
    Sum.elim (fun x => (fun _ => none, Function.update (fun _ => none) x.1 (some x.2)))
      fun x => (Function.update (fun _ => none) x.1 (some x.2), fun _ => none)
  have hm : Sum.elim repAct insAct = fun a => (m a).act := by
    funext a σ
    rcases a with ⟨k, v⟩ | ⟨r, k⟩ <;>
      refine Config.ext' (funext fun x => ?_) (funext fun x => ?_) <;>
      simp only [m, repAct, insAct, repair, install, Overwrite.act, Sum.elim_inl, Sum.elim_inr,
        Function.update_apply] <;> grind
  have hO : ∀ {C : Type} (f : C → K × V ⊕ R × K) r p p' v, p ≠ p' →
      Alike (m ∘ f) r p p' ∨ Only (m ∘ f) r p p' v → Only (m ∘ f) r p p' v := by
    rintro C f r p p' v hp (h | h) i hi u hu
    · have := h i hi
      rcases e : f i with ⟨k, w⟩ | ⟨s, k⟩ <;>
        simp [m, e, Function.update_apply] at this hu
      grind
    · exact h i hi u hu
  rw [hm]
  refine ⟨fut_union_le _ _ σ σ', fun h => (fut_overwrite_comp_iff (m ∘ f) (m ∘ g)).2 ?_ σ σ' h.1 h.2⟩
  intro r p p' v hf hg
  by_cases hp : p = p'
  · exact .inl (by simp [hp, Alike])
  · exact .inr ⟨hO f r p p' v hp hf, hO g r p p' v hp hg⟩

end Cascade.Organization.Occupancy.OperationClasses
