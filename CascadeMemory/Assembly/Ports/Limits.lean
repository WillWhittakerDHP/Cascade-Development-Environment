import CascadeMemory.Assembly.Ports.Translation

/-!
# Limits of translating pressure reports into allocations

* `z ∉ T` and `∃ t ∈ T, t ≠ z` agree iff `T = {z}`, or `T` is nonempty without `z` (`polarity_coincide_iff`).  They
  agree for every `z` iff `T` is a singleton (`polarity_coincide_iff_singleton`).
* The negated midpoint report against the total of the valve block, with one endpoint report withdrawn: they agree with
  the outlet report alone (`negMid_eq_valve_outlet_only`) and differ with the inlet report alone
  (`negMid_ne_valve_inlet_only`).
* Latent families that answer every sequence of acceptances and negations alike are equal (`future_equiv_iff_eq`).
* If labelled reports can also be withdrawn, and acceptances and negations are permanent and unlabelled, two report
  states behave alike iff their families agree after every set of withdrawals (`future_equiv_withdraw_iff`).
* Equal drops on two occasions do not carry a midpoint reading from the second back to the first
  (`equalDrops_valve_open`); equal supply as well does (`equalDrops_equalSupply_valve`).
-/

namespace Cascade.Assembly.Ports.Limits

open Ports

/-! ## Polarity -/

theorem polarity_coincide_iff {α : Type*} (T : Set α) (z : α) :
    (z ∉ T ↔ ∃ t ∈ T, t ≠ z) ↔ T = {z} ∨ z ∉ T ∧ T.Nonempty := by
  by_cases hz : z ∈ T
  · simp only [hz, not_true, false_iff, false_and, or_false, Set.eq_singleton_iff_unique_mem, true_and]
    push Not; rfl
  · have : T ≠ {z} := fun h => hz (h ▸ rfl)
    simp only [hz, not_false_iff, true_iff, this, true_and, false_or]
    exact exists_congr fun t => and_iff_left_of_imp fun h e => hz (e ▸ h)

theorem polarity_coincide_iff_singleton {α : Type*} [Nonempty α] (Tot : Set α) :
    (∀ z, (z ∉ Tot ↔ ∃ t ∈ Tot, t ≠ z)) ↔ ∃ t, Tot = {t} := by
  simp only [polarity_coincide_iff]
  constructor
  · intro h
    obtain ⟨z⟩ := ‹Nonempty α›
    obtain ⟨t, ht⟩ : Tot.Nonempty := (h z).elim (fun e => e ▸ Set.singleton_nonempty z) (·.2)
    exact ⟨t, (h t).resolve_right fun k => k.1 ht⟩
  · rintro ⟨t, rfl⟩ z
    by_cases e : z = t
    · exact .inl (by rw [e])
    · exact .inr ⟨e, t, rfl⟩

/-! ## Negation of the midpoint report under withdrawal of one endpoint -/

theorem negMid_eq_valve_outlet_only :
    acceptNot (accept base ⟨3, 8⟩) ⟨2, 20⟩ =
      {x | x ∈ accept base ⟨3, 8⟩ ∧ x.2 2 ≠ 12} := by
  ext x
  simp only [acceptNot, accept, Set.mem_setOf_eq, pressure_two, pressure_three]
  constructor
  · rintro ⟨⟨hb, h3⟩, h2⟩
    exact ⟨⟨hb, h3⟩, fun h => h2 (by linarith)⟩
  · rintro ⟨⟨hb, h3⟩, h2⟩
    exact ⟨⟨hb, h3⟩, fun h => h2 (by linarith)⟩

theorem negMid_ne_valve_inlet_only :
    acceptNot (accept base ⟨0, 60⟩) ⟨2, 20⟩ ≠
      {x | x ∈ accept base ⟨0, 60⟩ ∧ x.2 2 ≠ 12} := by
  intro h
  have hx : ((60 : ℝ), (![40, 0, 0] : Fin 3 → ℝ)) ∈
      {x : Latent | x ∈ accept base ⟨0, 60⟩ ∧ x.2 2 ≠ 12} := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i; fin_cases i <;> simp
    · simp
    · simp
  rw [← h] at hx
  apply hx.2
  simp only [pressure_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-! ## Future equivalence without withdrawal -/

theorem alloc_accept_node0_slice (F : Set Latent) (r : ℝ) :
    alloc (accept F ⟨0, r⟩) = {d | (r, d) ∈ F} := by
  ext d
  constructor
  · rintro ⟨⟨p, d'⟩, ⟨hF, hp⟩, rfl⟩
    simp only [pressure_zero] at hp
    subst hp
    exact hF
  · intro hd
    exact ⟨(r, d), ⟨hd, rfl⟩, rfl⟩

theorem future_equiv_iff_eq (F G : Set Latent) :
    (∀ ss, alloc (applySteps F ss) = alloc (applySteps G ss)) ↔ F = G := by
  constructor
  · intro h
    ext ⟨p, d⟩
    have h1 := h [.inl ⟨0, p⟩]
    simp only [applySteps, step, alloc_accept_node0_slice] at h1
    exact Set.ext_iff.mp h1 d
  · rintro rfl _
    rfl

/-! ## Future equivalence with withdrawal by label -/

/-- Operations: accept or negate an (unlabelled, permanent) raw report, or withdraw a label. -/
inductive Op
  | acc (r : Ports.Report)
  | rej (r : Ports.Report)
  | wd (l : Label)

/-- A state: the labelled reports and the permanent constraint of accepted steps. -/
abbrev St := Finset LReport × Set Latent

def run (st : St) : List Op → St
  | [] => st
  | .acc r :: os => run (st.1, accept st.2 r) os
  | .rej r :: os => run (st.1, acceptNot st.2 r) os
  | .wd l :: os => run (withdraw st.1 l, st.2) os

/-- The observation: the allocation family of the state. -/
def obs (st : St) : Set (Fin 3 → ℝ) := alloc (Fam st.1 ∩ st.2)

/-- Remove every report whose label lies in `W`. -/
def strip (S : Finset LReport) (W : Finset Label) : Finset LReport :=
  S.filter (fun r => r.label ∉ W)

def wds : List Op → Finset Label
  | [] => ∅
  | .wd l :: os => insert l (wds os)
  | _ :: os => wds os

def cons : List Op → Set Latent
  | [] => Set.univ
  | .acc r :: os => {x | pressure x r.node = r.value} ∩ cons os
  | .rej r :: os => {x | pressure x r.node ≠ r.value} ∩ cons os
  | .wd _ :: os => cons os

lemma strip_empty (S : Finset LReport) : strip S ∅ = S := by
  simp [strip]

lemma strip_withdraw (S : Finset LReport) (l : Label) (W : Finset Label) :
    strip (withdraw S l) W = strip S (insert l W) := by
  ext r
  simp only [strip, withdraw, Finset.mem_filter, Finset.mem_insert, not_or]
  tauto

lemma run_eq (os : List Op) : ∀ S G, run (S, G) os = (strip S (wds os), G ∩ cons os) := by
  induction os with
  | nil => intro S G; simp [run, wds, cons, strip_empty]
  | cons o os ih =>
    intro S G
    cases o with
    | acc r =>
      simp only [run, wds, cons]
      rw [ih]
      congr 1
      ext x; simp [accept, and_assoc]
    | rej r =>
      simp only [run, wds, cons]
      rw [ih]
      congr 1
      ext x; simp [acceptNot, and_assoc]
    | wd l =>
      simp only [run, wds, cons]
      rw [ih, strip_withdraw]

lemma wds_map_append (L : List Label) (os : List Op) :
    wds (L.map Op.wd ++ os) = L.toFinset ∪ wds os := by
  induction L with
  | nil => simp
  | cons l L ih =>
    simp only [List.map_cons, List.cons_append, wds, ih, List.toFinset_cons,
      Finset.insert_union]

lemma cons_map_append (L : List Label) (os : List Op) :
    cons (L.map Op.wd ++ os) = cons os := by
  induction L with
  | nil => simp
  | cons l L ih => simp only [List.map_cons, List.cons_append, cons, ih]

theorem future_equiv_withdraw_iff (S S' : Finset LReport) :
    (∀ os, obs (run (S, Set.univ) os) = obs (run (S', Set.univ) os)) ↔
      ∀ W : Finset Label, Fam (strip S W) = Fam (strip S' W) := by
  constructor
  · intro h W
    ext ⟨p, d⟩
    have h1 := h (W.toList.map Op.wd ++ [Op.acc ⟨0, p⟩])
    simp only [obs, run_eq, wds_map_append, cons_map_append, Finset.toList_toFinset,
      wds, cons, Finset.union_empty, Set.univ_inter, Set.inter_univ] at h1
    have h2 : ∀ F : Set Latent, alloc (F ∩ {x | pressure x (0 : Fin 4) = p}) = {d | (p, d) ∈ F} := by
      intro F
      have := alloc_accept_node0_slice F p
      rw [← this]
      rfl
    rw [h2, h2] at h1
    exact Set.ext_iff.mp h1 d
  · intro h os
    simp only [obs, run_eq, h]

/-! ## Two occasions -/

/-- Two occasions: inlet 60 and outlet 8 on the first, midpoint 20 on the second, drops equal on both. -/
def twoOcc : Set (Latent × Latent) :=
  {u | u.1 ∈ base ∧ u.2 ∈ base ∧ pressure u.1 0 = 60 ∧ pressure u.1 3 = 8 ∧
    pressure u.2 2 = 20 ∧ u.1.2 = u.2.2}

theorem equalDrops_valve_open :
    ∃ u ∈ twoOcc, ∃ v ∈ twoOcc, u.1.2 2 ≠ v.1.2 2 := by
  refine ⟨((60, ![52, 0, 0]), (72, ![52, 0, 0])), ?_, ((60, ![40, 0, 12]), (60, ![40, 0, 12])), ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, rfl⟩
    · intro i; fin_cases i <;> simp
    · intro i; fin_cases i <;> simp
    · simp
    · simp; norm_num
    · simp; norm_num
  · refine ⟨?_, ?_, ?_, ?_, ?_, rfl⟩
    · intro i; fin_cases i <;> simp
    · intro i; fin_cases i <;> simp
    · simp
    · simp; norm_num
    · simp; norm_num
  · simp

theorem equalDrops_equalSupply_valve (u : Latent × Latent) (hu : u ∈ twoOcc)
    (hs : u.1.1 = u.2.1) : u.1.2 2 = 12 := by
  obtain ⟨-, -, h0, h3, h2, hd⟩ := hu
  simp only [pressure_zero, pressure_two, pressure_three] at h0 h3 h2
  rw [← hd, ← hs] at h2
  linarith

end Cascade.Assembly.Ports.Limits
