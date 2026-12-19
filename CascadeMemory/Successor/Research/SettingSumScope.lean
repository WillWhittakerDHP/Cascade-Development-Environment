import Research.SettingSum

/-!
# Research.SettingSumScope — catalogues and the scope report through a sum of settings
(B1-A06, formalizer-2)

`sumCatalogue` numbers the premises of a question of summand `i` as summand `i`'s catalogue does.
`askScoped` at the door agrees with `askScoped` in the summand: the reply is the summand's reply
through `upOut`; the scope and the single removals say the same, answers tagged by the index and
refusals related up to their trial logs (`RefLift`).  Ends with a two-summand example.
-/

set_option linter.unusedSectionVars false

namespace Cascade.Answer.SettingSum

open Cascade.Answer

variable {ι : Type} [DecidableEq ι] {S : ι → Setting} [Repr ι] {name : String} {is : List ι}
  {complete : ∀ i, i ∈ is} {nodup : is.Nodup}

/-- **The catalogue of the sum**: the summand's premises. -/
def sumCatalogue (C : ∀ i, Catalogue (S i)) : Catalogue (sum S name is complete nodup) where
  size := fun Q => (C Q.1).size Q.2
  keep := fun Q K => (⟨Q.1, (C Q.1).keep Q.2 K⟩ : Σ j, (S j).Q)
  keep_all := by
    rintro ⟨i, q⟩
    show (⟨i, (C i).keep q (fun _ => true)⟩ : Σ j, (S j).Q) = ⟨i, q⟩
    rw [(C i).keep_all]
  keep_congr := by
    rintro ⟨i, q⟩ K K' h
    show (⟨i, (C i).keep q K⟩ : Σ j, (S j).Q) = ⟨i, (C i).keep q K'⟩
    rw [(C i).keep_congr q K K' h]

instance sumDecA [∀ i, DecidableEq (S i).A] : DecidableEq (sum S name is complete nodup).A :=
  inferInstanceAs (DecidableEq (Σ i, (S i).A))

/-- Refusals related up to their trial logs. -/
inductive RefLift {κ κ' : Type} : Refusal κ → Refusal κ' → Prop
  | invalid (d : Decline) : RefLift (.invalid d) (.invalid d)
  | allDeclined (t : List (κ × Decline)) (t' : List (κ' × Decline)) : RefLift (.allDeclined t) (.allDeclined t')

variable (S) in
/-- A scope of the sum and a scope of summand `i` that say the same, answers tagged by `i`, refusals
related up to their trial logs. -/
inductive ScopeLift (i : ι) : Scope (Σ j, (S j).Id) (Σ j, (S j).A) → Scope (S i).Id (S i).A → Prop
  | onlyWarranted : ScopeLift i .onlyWarranted .onlyWarranted
  | warranted : ScopeLift i .warranted .warranted
  | restsOnAdded (b : (S i).A) : ScopeLift i (.restsOnAdded ⟨i, b⟩) (.restsOnAdded b)
  | dependsOnUnclassified (b : (S i).A) :
      ScopeLift i (.dependsOnUnclassified ⟨i, b⟩) (.dependsOnUnclassified b)
  | notAnalysed (r : Refusal (Σ j, (S j).Id)) (r' : Refusal (S i).Id) :
      RefLift r r' → ScopeLift i (.notAnalysed r) (.notAnalysed r')
  | noAnswer : ScopeLift i .noAnswer .noAnswer

variable (S) in
/-- A single removal of the sum and of summand `i` that say the same. -/
inductive AblLift (i : ι) : Ablation (Σ j, (S j).Id) (Σ j, (S j).A) → Ablation (S i).Id (S i).A → Prop
  | needed (b : (S i).A) : AblLift i (.needed ⟨i, b⟩) (.needed b)
  | dispensable : AblLift i .dispensable .dispensable
  | notRun (r : Refusal (Σ j, (S j).Id)) (r' : Refusal (S i).Id) :
      RefLift r r' → AblLift i (.notRun r) (.notRun r')

variable [∀ i, DecidableEq (S i).A]

theorem sum_scopeOf (C : ∀ i, Catalogue (S i)) (P : ∀ i, (S i).Policy) (i : ι) (q : (S i).Q)
    (tags : List Status) (a : (S i).A) :
    ScopeLift S i
      (Setting.scopeOf (S := sum S name is complete nodup) (sumCatalogue C) P ⟨i, q⟩ tags ⟨i, a⟩)
      (Setting.scopeOf (C i) (P i) q tags a) := by
  unfold Setting.scopeOf
  dsimp only [sumCatalogue]
  rw [sum_askWith, sum_askWith]
  by_cases hall : (List.range ((C i).size q)).all (warrantedSet tags) = true
  · simp only [hall, ↓reduceIte]; exact .onlyWarranted
  simp only [hall, Bool.false_eq_true, ↓reduceIte]
  cases hw : (S i).askWith (P i) ((C i).keep q (warrantedSet tags)) with
  | refused rf =>
    cases rf with
    | invalid d => exact .notAnalysed _ _ (.invalid d)
    | allDeclined t => exact .notAnalysed _ _ (.allDeclined _ t)
  | answered b r0 =>
    simp only [upOut]
    by_cases hba : b = a
    · subst hba
      simp only [↓reduceIte]
      split
      · exact .warranted
      · rename_i hne; exact absurd rfl hne
    simp only [hba, ↓reduceIte]
    split
    · rename_i he; exact absurd (sigma_mk_inj he) hba
    by_cases hany : (List.range ((C i).size q)).any (fun k => statusAt tags k == .unknown) = true
    · simp only [hany, ↓reduceIte]
      cases hu : (S i).askWith (P i) ((C i).keep q (unaddedSet tags)) with
      | refused rf =>
        cases rf with
        | invalid d => exact .notAnalysed _ _ (.invalid d)
        | allDeclined t => exact .notAnalysed _ _ (.allDeclined _ t)
      | answered c r1 =>
        simp only [upOut]
        by_cases hca : c = a
        · subst hca
          simp only [↓reduceIte]
          split
          · exact .dependsOnUnclassified b
          · rename_i hne; exact absurd rfl hne
        · simp only [hca, ↓reduceIte]
          split
          · rename_i he; exact absurd (sigma_mk_inj he) hca
          · exact .restsOnAdded c
    · simp only [hany, Bool.false_eq_true, ↓reduceIte]; exact .restsOnAdded b

theorem sum_ablate (C : ∀ i, Catalogue (S i)) (P : ∀ i, (S i).Policy) (i : ι) (q : (S i).Q)
    (a : (S i).A) (k : Nat) :
    AblLift S i (Setting.ablate (S := sum S name is complete nodup) (sumCatalogue C) P ⟨i, q⟩ ⟨i, a⟩ k)
      (Setting.ablate (C i) (P i) q a k) := by
  unfold Setting.ablate
  dsimp only [sumCatalogue]
  rw [sum_askWith]
  cases h : (S i).askWith (P i) ((C i).keep q (allBut k)) with
  | refused rf =>
    cases rf with
    | invalid d => exact .notRun _ _ (.invalid d)
    | allDeclined t => exact .notRun _ _ (.allDeclined _ t)
  | answered b r0 =>
    simp only [upOut]
    by_cases hba : b = a
    · subst hba
      simp only [↓reduceIte]
      split
      · exact .dispensable
      · rename_i hne; exact absurd rfl hne
    · simp only [hba, ↓reduceIte]
      split
      · rename_i he; exact absurd (sigma_mk_inj he) hba
      · exact .needed b

theorem forall₂_map_same {α β γ : Type} {R : β → γ → Prop} {f : α → β} {g : α → γ} (h : ∀ x, R (f x) (g x)) :
    ∀ l : List α, List.Forall₂ R (l.map f) (l.map g)
  | [] => .nil
  | x :: l => .cons (h x) (forall₂_map_same h l)

/-- **The reply of `askScoped` at the door is the summand's reply, through `upOut`.** -/
theorem sum_askScoped_reply (C : ∀ i, Catalogue (S i)) (P : ∀ i, (S i).Policy) (i : ι) (q : (S i).Q)
    (tags : List Status) :
    (Setting.askScoped (S := sum S name is complete nodup) (sumCatalogue C) P ⟨i, q⟩ tags).reply =
      upOut S is P i q (Setting.askScoped (C i) (P i) q tags).reply := by
  have e1 := Setting.askScoped_reply (S := sum S name is complete nodup) (C := sumCatalogue C) (p := P)
    (q := ⟨i, q⟩) (tags := tags)
  have e2 := Setting.askScoped_reply (C := C i) (p := P i) (q := q) (tags := tags)
  rw [e2]; exact e1.trans (sum_askWith P i q)

/-- **The scope at the door says what the summand's scope says.** -/
theorem sum_askScoped_scope (C : ∀ i, Catalogue (S i)) (P : ∀ i, (S i).Policy) (i : ι) (q : (S i).Q)
    (tags : List Status) :
    ScopeLift S i (Setting.askScoped (S := sum S name is complete nodup) (sumCatalogue C) P ⟨i, q⟩ tags).scope
      (Setting.askScoped (C i) (P i) q tags).scope := by
  cases h : (S i).askWith (P i) q with
  | answered a r0 =>
    rw [Setting.askScoped_scope_of_answered h,
      Setting.askScoped_scope_of_answered ((sum_askWith_answered_iff (name := name) (complete := complete)
        (nodup := nodup)).2 h)]
    exact sum_scopeOf C P i q tags a
  | refused rf =>
    have h2 : (sum S name is complete nodup).askWith P ⟨i, q⟩ = upOut S is P i q (.refused rf) := by
      rw [sum_askWith, h]
    have h3 : ∃ r', (sum S name is complete nodup).askWith P ⟨i, q⟩ = .refused r' := by
      rw [h2]; cases rf <;> exact ⟨_, rfl⟩
    rw [(Setting.scope_noAnswer_iff (C := C i) (p := P i) (q := q) (tags := tags)).2 ⟨rf, h⟩,
      (Setting.scope_noAnswer_iff (S := sum S name is complete nodup) (C := sumCatalogue C) (p := P)
        (q := ⟨i, q⟩) (tags := tags)).2 h3]
    exact .noAnswer

/-- **The single removals at the door say what the summand's say**, premise by premise. -/
theorem sum_askScoped_ablations (C : ∀ i, Catalogue (S i)) (P : ∀ i, (S i).Policy) (i : ι) (q : (S i).Q)
    (tags : List Status) :
    List.Forall₂ (fun x y => x.1 = y.1 ∧ AblLift S i x.2 y.2)
      (Setting.askScoped (S := sum S name is complete nodup) (sumCatalogue C) P ⟨i, q⟩ tags).ablations
      (Setting.askScoped (C i) (P i) q tags).ablations := by
  cases h : (S i).askWith (P i) q with
  | answered a r0 =>
    rw [Setting.askScoped_ablations_of_answered h,
      Setting.askScoped_ablations_of_answered ((sum_askWith_answered_iff (name := name) (complete := complete)
        (nodup := nodup)).2 h)]
    unfold Setting.ablations
    exact forall₂_map_same (fun k => ⟨rfl, sum_ablate C P i q a k⟩) _
  | refused rf =>
    have hs : (Setting.askScoped (C i) (P i) q tags).ablations = [] := by
      unfold Setting.askScoped; rw [h]
    have h2 : (sum S name is complete nodup).askWith P ⟨i, q⟩ = upOut S is P i q (.refused rf) := by
      rw [sum_askWith, h]
    have hS : (Setting.askScoped (S := sum S name is complete nodup) (sumCatalogue C) P ⟨i, q⟩ tags).ablations
        = [] := by
      unfold Setting.askScoped; rw [h2]; cases rf <;> rfl
    rw [hs, hS]; exact .nil

/-! ## `Fin n` as index -/

/-- The sum of `n` settings indexed by `Fin n`. -/
def sumFin {n : Nat} (T : Fin n → Setting) (nm : String) : Setting :=
  sum T nm (List.finRange n) (fun i => List.mem_finRange i) (List.nodup_finRange n)

/-! ## A two-summand example -/

namespace Example

def parityRoute : Route Unit Nat Bool (fun n b => b = (n % 2 == 0)) where
  id := ()
  Pre := fun _ => True
  cls := fun _ => true
  cls_sound := fun _ _ => trivial
  exec := fun n => .answer (n % 2 == 0)
  agree := by intro q a _ h; injection h with h; exact h.symm

def info0 : RouteInfo :=
  { label := "x", question := "", routeDecl := `x, agreement := `x, classTest := "", procedure := "",
    declines := "" }

def parity : Setting where
  name := "parity"
  Q := Nat
  A := Bool
  Correct := fun n b => b = (n % 2 == 0)
  Id := Unit
  routes := [()]
  routes_complete := fun _ => by simp
  info := fun _ => info0
  Policy := Unit
  default := ()
  validate := fun _ => none
  registry := fun _ => [parityRoute]
  distinct := fun _ => by simp

/-- Successor below an allowance of 10; declines at the allowance. -/
def succRoute : Route Unit Nat Nat (fun n m => m = n + 1) where
  id := ()
  Pre := fun _ => True
  cls := fun _ => true
  cls_sound := fun _ _ => trivial
  exec := fun n => if n < 10 then .answer (n + 1) else .decline (.resource "succ" 10)
  agree := by
    intro q a _ h
    by_cases hq : q < 10
    · rw [if_pos hq] at h; injection h with h; exact h.symm
    · rw [if_neg hq] at h; cases h

def succ : Setting where
  name := "succ"
  Q := Nat
  A := Nat
  Correct := fun n m => m = n + 1
  Id := Unit
  routes := [()]
  routes_complete := fun _ => by simp
  info := fun _ => info0
  Policy := Unit
  default := ()
  validate := fun _ => none
  registry := fun _ => [succRoute]
  distinct := fun _ => by simp

def two : Bool → Setting
  | false => parity
  | true => succ

def door : Setting :=
  sum two "door" [false, true] (fun b => by cases b <;> simp) (by simp)

/-- Parity of 3, through the door. -/
example : door.askWith door.default (⟨false, (3 : Nat)⟩ : Σ b, (two b).Q) =
    .answered (⟨false, (false : Bool)⟩ : Σ b, (two b).A) (⟨false, ()⟩ : Σ b, (two b).Id) := by
  rfl

/-- Successor of 3, through the door. -/
example : door.askWith door.default (⟨true, (3 : Nat)⟩ : Σ b, (two b).Q) =
    .answered (⟨true, (4 : Nat)⟩ : Σ b, (two b).A) (⟨true, ()⟩ : Σ b, (two b).Id) := by
  rfl

/-- Boundary: a refusal of the succ summand at its allowance; the door's log also lists the parity
route, which failed its class test on a succ question. -/
example : door.askWith door.default (⟨true, (12 : Nat)⟩ : Σ b, (two b).Q) =
    .refused (.allDeclined [((⟨false, ()⟩ : Σ b, (two b).Id), .outsideClass "class test failed"),
      ((⟨true, ()⟩ : Σ b, (two b).Id), .resource "succ" 10)]) := by
  rfl

/-- The same refusal in the summand lists only its own route. -/
example : succ.askWith succ.default (12 : Nat) =
    .refused (.allDeclined [(((), .resource "succ" 10) : Unit × Decline)]) := by
  rfl

/-- The door is functional, because both summands are (by the generic theorem). -/
example : door.Functional :=
  sum_functional_iff.2 (fun b => by
    cases b
    · intro q a b ha hb; show a = b; exact ha.trans hb.symm
    · intro q a b ha hb; show a = b; exact ha.trans hb.symm)

end Example

end Cascade.Answer.SettingSum
