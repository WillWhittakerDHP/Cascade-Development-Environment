import Cascade.Support
import Inquiry.Apparent
import Inquiry.Closure

/-!
# A005 — the relevance closure's separation step in the language of support theory

The ground constraints `cs` of `Inquiry.Locality` are read as a premise catalogue
(`Cascade.Support`):

* situations `M := GV → Nat` (assignments), background `base vs dom` = the assignments that put every
  listed variable in its domain;
* premise `c : G` holds at `w` when `c.eval w = true`;
* the question is `w ↦ w u0`;
* the catalogue is `cat cs = {c | c ∈ cs}` (a list read as a set: duplicates collapse).

Then `fam (base vs dom) prem (cat cs) w ↔ Inquiry.Sol vs dom cs w` holds by definition (`mem_fam_cat`).

**Common theorem** (`Gluable.support_subset`, `Gluable.not_relevant`): if any situation admitted by the
`I`-part of a sub-catalogue can be glued to one admitted by the whole sub-catalogue with the same answer,
every support lies in `I` and no premise outside `I` is relevant.  Both the separation step and the
polarity-certificate step are instances.
-/

namespace A005.SepSupport
open Cascade Cascade.Support Cascade.Answer Inquiry

/-! ## 1. Abstract: a gluable part of a catalogue carries every support -/

section Abstract
variable {M A P : Type} {base : Set M} {prem : P → M → Prop} {q : M → A} {X : Set A}

/-- `I` is **gluable** within `C`: whatever a sub-catalogue's `I`-part admits can be completed to a
situation the whole sub-catalogue admits, with the same answer. -/
def Gluable (base : Set M) (prem : P → M → Prop) (q : M → A) (C I : Set P) : Prop :=
  ∀ S ⊆ C, ∀ m ∈ fam base prem (S ∩ I), ∃ m' ∈ fam base prem S, q m' = q m

theorem Gluable.excludes_iff {C I S : Set P} (hg : Gluable base prem q C I) (hS : S ⊆ C) :
    Excludes base prem q X S ↔ Excludes base prem q X (S ∩ I) := by
  constructor
  · intro h m hm
    obtain ⟨m', hm', he⟩ := hg S hS m hm
    rw [← he]; exact h m' hm'
  · intro h; exact h.mono Set.inter_subset_left

/-- **Every support lies in the gluable part.** -/
theorem Gluable.support_subset {C I S : Set P} (hg : Gluable base prem q C I)
    (hS : IsSupport base prem q X C S) : S ⊆ I := by
  intro p hp
  by_contra hpI
  have hx := (hg.excludes_iff hS.1).1 hS.2.1
  exact hS.2.2 (S ∩ I) (Set.ssubset_iff_subset_ne.2
    ⟨Set.inter_subset_left, fun e => hpI ((Set.ext_iff.mp e p).2 hp).2⟩) hx

/-- **No premise outside the gluable part is relevant.** -/
theorem Gluable.not_relevant {C I : Set P} (hg : Gluable base prem q C I) {p : P} (hp : p ∉ I) :
    ¬ Relevant base prem q X C p := by
  rintro ⟨S, hS, hpS⟩; exact hp (hg.support_subset hS hpS)

end Abstract

/-! ## 2. The ground constraints as a premise catalogue -/

/-- Situations: assignments putting every listed variable in its domain. -/
def base (vs : List GV) (dom : GV → List Nat) : Set (GV → Nat) := {w | ∀ u ∈ vs, w u ∈ dom u}

/-- A ground constraint as a premise. -/
def prem (c : G) (w : GV → Nat) : Prop := c.eval w = true

/-- The question: the value of `u0`. -/
def qv (u0 : GV) (w : GV → Nat) : Nat := w u0

/-- The catalogue of a constraint list. -/
def cat (cs : List G) : Set G := {c | c ∈ cs}

/-- The inside constraints. -/
def ins (P : GV → Bool) : Set G := {c | inside P c = true}

/-- The outside part (constraints not inside `P`, over variables not in `P`) is satisfiable. -/
def OutsideSat (vs : List GV) (dom : GV → List Nat) (cs : List G) (P : GV → Bool) : Prop :=
  ∃ w, Sol (vs.filter (fun u => !P u)) dom (cs.filter (fun c => !inside P c)) w

theorem mem_fam_cat {vs : List GV} {dom : GV → List Nat} {cs : List G} {w : GV → Nat} :
    w ∈ fam (base vs dom) prem (cat cs) ↔ Sol vs dom cs w := Iff.rfl

/-- The executable check `Inquiry.sepCheck` gives `Separated` and the answer variable inside. -/
theorem separated_of_sepCheck {cs : List G} {P : GV → Bool} (h : sepCheck cs P = true) :
    Separated P cs ∧ P .ans = true := by
  simp only [sepCheck, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at h
  refine ⟨fun c hc => ?_, h.1⟩
  rcases h.2 c hc with h' | h'
  · exact Or.inl h'
  · exact Or.inr fun u hu => by simpa using h' u hu

theorem cat_inter_ins (cs : List G) (P : GV → Bool) :
    cat cs ∩ ins P = cat (cs.filter (inside P)) := by
  ext c; simp [cat, ins, List.mem_filter]

/-! ## 3. Claim (1): with the outside satisfiable, supports lie inside -/

section Inside
variable (vs : List GV) (dom : GV → List Nat) (cs : List G) (P : GV → Bool)

/-- **Separation as gluing.** -/
theorem gluable_sep (hsep : Separated P cs) (u0 : GV) (hu0 : P u0 = true)
    (hout : OutsideSat vs dom cs P) :
    Gluable (base vs dom) prem (qv u0) (cat cs) (ins P) := by
  obtain ⟨w2, hd2, hc2⟩ := hout
  intro S hS w hw
  obtain ⟨hd, hc⟩ := hw
  let w' : GV → Nat := fun u => if P u then w u else w2 u
  refine ⟨w', ⟨fun u hu => ?_, fun c hcS => ?_⟩, by simp [qv, w', hu0]⟩
  · by_cases hp : P u = true
    · simp only [w', hp, ite_true]; exact hd u hu
    · have hp' : P u = false := by simpa using hp
      simp only [w', hp', Bool.false_eq_true, ite_false]
      exact hd2 u (List.mem_filter.mpr ⟨hu, by simp [hp']⟩)
  · have hccs : c ∈ cs := hS hcS
    show c.eval w' = true
    by_cases hin : inside P c = true
    · have hall : ∀ u ∈ c.vars, P u = true := fun u hu => List.all_eq_true.mp hin u hu
      rw [G.eval_congr c (w' := w) (fun u hu => by simp [w', hall u hu])]
      exact hc c ⟨hcS, hin⟩
    · have hout : ∀ u ∈ c.vars, P u = false := by
        rcases hsep c hccs with h | h
        · exact absurd (List.all_eq_true.mpr h) hin
        · exact h
      rw [G.eval_congr c (w' := w2) (fun u hu => by simp [w', hout u hu])]
      exact hc2 c (List.mem_filter.mpr ⟨hccs, by simpa using hin⟩)

variable {vs dom cs P}

/-- **(1a) Every support lies within the inside constraints.** -/
theorem support_inside (hsep : Separated P cs) {u0 : GV} (hu0 : P u0 = true)
    (hout : OutsideSat vs dom cs P) {X : Set Nat} {S : Set G}
    (hS : IsSupport (base vs dom) prem (qv u0) X (cat cs) S) : ∀ c ∈ S, inside P c = true :=
  fun _ hc => (gluable_sep vs dom cs P hsep u0 hu0 hout).support_subset hS hc

/-- **(1b) No outside constraint is relevant**, to the exclusion of any answer set. -/
theorem outside_not_relevant (hsep : Separated P cs) {u0 : GV} (hu0 : P u0 = true)
    (hout : OutsideSat vs dom cs P) (X : Set Nat) {c : G} (hc : inside P c = false) :
    ¬ Relevant (base vs dom) prem (qv u0) X (cat cs) c :=
  (gluable_sep vs dom cs P hsep u0 hu0 hout).not_relevant (by simp [ins, hc])

/-- **(1c) The catalogue excludes exactly what its inside part excludes.** -/
theorem excludes_iff_inside (hsep : Separated P cs) {u0 : GV} (hu0 : P u0 = true)
    (hout : OutsideSat vs dom cs P) (X : Set Nat) :
    Excludes (base vs dom) prem (qv u0) X (cat cs) ↔
      Excludes (base vs dom) prem (qv u0) X (cat (cs.filter (inside P))) := by
  rw [← cat_inter_ins]
  exact (gluable_sep vs dom cs P hsep u0 hu0 hout).excludes_iff subset_rfl

end Inside

/-! ## 4. Claim (2): with the outside unsatisfiable, an outside-only support excludes everything -/

section Outside
variable {vs : List GV} {dom : GV → List Nat} {cs : List G} {P : GV → Bool}

theorem outside_excludes (hunsat : ¬ OutsideSat vs dom cs P) (u0 : GV) (X : Set Nat) :
    Excludes (base vs dom) prem (qv u0) X (cat (cs.filter (fun c => !inside P c))) := by
  intro w hw _
  exact hunsat ⟨w, fun u hu => hw.1 u (List.mem_filter.mp hu).1, fun c hc => hw.2 c hc⟩

/-- **(2) Some support consists of outside constraints only** (for every answer set `X`, in
particular `Set.univ`: no admissible situation).  Needs neither separation nor `P u0`. -/
theorem outside_support (hunsat : ¬ OutsideSat vs dom cs P) (u0 : GV) (X : Set Nat) :
    ∃ S : Finset G, (∀ c ∈ S, c ∈ cs ∧ inside P c = false) ∧
      IsSupport (base vs dom) prem (qv u0) X (cat cs) ↑S := by
  classical
  let T : Finset G := (cs.filter (fun c => !inside P c)).toFinset
  have hT : (↑T : Set G) = cat (cs.filter (fun c => !inside P c)) := by
    ext c; simp [T, cat]
  obtain ⟨S, hST, hS⟩ := exists_support (base := base vs dom) (prem := prem) (q := qv u0)
    (X := X) (C := cat cs) T
    (by intro c hc; rw [hT] at hc; exact (List.mem_filter.mp hc).1)
    (by rw [hT]; exact outside_excludes hunsat u0 X)
  refine ⟨S, fun c hc => ?_, hS⟩
  have := hST hc
  simp only [T, List.mem_toFinset, List.mem_filter, Bool.not_eq_true'] at this
  exact this

/-- **(2') When the inside part is satisfiable, every support of "no admissible situation" meets the
outside.**  (The abstract form of `Inquiry.Examples.drop_remote_unsound`: dropping the outside loses
the exclusion of every answer.) -/
theorem support_univ_meets_outside (hin : ∃ w, Sol vs dom (cs.filter (inside P)) w) {u0 : GV}
    {S : Set G} (hS : IsSupport (base vs dom) prem (qv u0) Set.univ (cat cs) S) :
    ∃ c ∈ S, inside P c = false := by
  refine by_contra fun h => ?_
  have h' : ∀ c ∈ S, inside P c = true := fun c hc => by
    cases e : inside P c
    · exact absurd ⟨c, hc, e⟩ h
    · rfl
  obtain ⟨w, hd, hc⟩ := hin
  exact hS.2.1 w ⟨hd, fun c hcS => hc c (List.mem_filter.mpr ⟨hS.1 hcS, h' c hcS⟩)⟩ trivial

/-- **Dichotomy.**  Over a nonempty background, with a separated system and the answer variable
inside, some outside constraint is relevant to "no admissible situation" iff the outside part is
unsatisfiable. -/
theorem outside_relevant_iff (hsep : Separated P cs) {u0 : GV} (hu0 : P u0 = true)
    (hbase : (base vs dom).Nonempty) :
    (∃ c, c ∈ cs ∧ inside P c = false ∧
        Relevant (base vs dom) prem (qv u0) Set.univ (cat cs) c) ↔
      ¬ OutsideSat vs dom cs P := by
  constructor
  · rintro ⟨c, -, hci, hrel⟩ hout
    exact outside_not_relevant hsep hu0 hout Set.univ hci hrel
  · intro hunsat
    classical
    obtain ⟨S, hSo, hS⟩ := outside_support hunsat u0 Set.univ
    by_cases hne : S.Nonempty
    · obtain ⟨c, hcS⟩ := hne
      exact ⟨c, (hSo c hcS).1, (hSo c hcS).2, ↑S, hS, hcS⟩
    · exfalso
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      obtain ⟨w, hw⟩ := hbase
      exact hS.2.1 w ⟨hw, by simp⟩ trivial

end Outside

/-! ## 5. Claim (3): polarity certificates

A fixing `σ` is applied *syntactically* (`fixG σ`); the separation is checked on the reduced
constraints, but the catalogue is the **original** constraints.  A constraint whose reduced form is
outside `P` couples to the answer block (if at all) only through fixed bits.  The certificate is
needed only for the constraints whose reduced form is inside. -/

section Polarity
variable (vs : List GV) (dom : GV → List Nat) (cs : List G) (P : GV → Bool) (σ : Fixing)

/-- The reduced remainder (reduced constraints outside `P`, over unfixed variables not in `P`) is
satisfiable. -/
def ReducedOutsideSat : Prop :=
  ∃ w2, (∀ u ∈ vs, P u = false → σ u = none → w2 u ∈ dom u) ∧
    ∀ c ∈ cs, inside P (fixG σ c) = false → (fixG σ c).eval w2 = true

/-- The original constraints whose reduced form is inside. -/
def insFix : Set G := {c | inside P (fixG σ c) = true}

theorem gluable_fix (hbool : ∀ u k, σ u = some k → dom u = [0, 1] ∧ k ≤ 1)
    (hcov : ∀ c ∈ cs, ∀ u ∈ c.vars, u ∈ vs)
    (hm : ∀ c ∈ cs, inside P (fixG σ c) = true → monoOK σ true c = true)
    (hsep : Separated P (cs.map (fixG σ))) (u0 : GV) (hu0 : P u0 = true) (hσ0 : σ u0 = none)
    (hout : ReducedOutsideSat vs dom cs P σ) :
    Gluable (base vs dom) prem (qv u0) (cat cs) (insFix P σ) := by
  classical
  obtain ⟨w2, hd2, hc2⟩ := hout
  intro S hS w hw
  obtain ⟨hd, hc⟩ := hw
  -- fixed variables outside `vs` occur in no constraint: give them a Boolean value
  let wB : GV → Nat := fun u => if (σ u).isSome ∧ u ∉ vs then 0 else w u
  have hagree : ∀ u ∈ vs, wB u = w u := fun u hu => by simp [wB, hu]
  have hb : ∀ u k, σ u = some k → wB u = 0 ∨ wB u = 1 := by
    intro u k hu
    by_cases hv : u ∈ vs
    · have h1 := hd u hv
      rw [(hbool u k hu).1] at h1
      rw [hagree u hv]; simpa using h1
    · left; simp [wB, hu, hv]
  let g : GV → Nat := fun u => if P u then wB u else w2 u
  refine ⟨over σ g, ⟨fun u hu => ?_, fun c hcS => ?_⟩, ?_⟩
  · cases hu' : σ u with
    | some k =>
      rw [over_some hu' g]
      obtain ⟨hdom, hk⟩ := hbool u k hu'
      rw [hdom]
      rcases Nat.lt_or_ge k 1 with h | h
      · have : k = 0 := by omega
        simp [this]
      · have : k = 1 := by omega
        simp [this]
    | none =>
      rw [over_none hu' g]
      by_cases hp : P u = true
      · simp only [g, hp, ite_true]; rw [hagree u hu]; exact hd u hu
      · have hp' : P u = false := by simpa using hp
        simp only [g, hp', Bool.false_eq_true, ite_false]
        exact hd2 u hu hp' hu'
  · have hccs : c ∈ cs := hS hcS
    show c.eval (over σ g) = true
    rw [← eval_fixG]
    by_cases hin : inside P (fixG σ c) = true
    · have hall : ∀ u ∈ (fixG σ c).vars, P u = true :=
        fun u hu => List.all_eq_true.mp hin u hu
      rw [G.eval_congr (fixG σ c) (w' := wB) (fun u hu => by simp [g, hall u hu]), eval_fixG]
      have hcw : c.eval wB = true := by
        rw [G.eval_congr c (w' := w) (fun u hu => hagree u (hcov c hccs u hu))]
        exact hc c ⟨hcS, hin⟩
      exact (monoOK_spec σ wB hb c true (hm c hccs hin)).1 rfl hcw
    · have hin' : inside P (fixG σ c) = false := by simpa using hin
      have hout : ∀ u ∈ (fixG σ c).vars, P u = false := by
        rcases hsep (fixG σ c) (List.mem_map_of_mem hccs) with h | h
        · exact absurd (List.all_eq_true.mpr h) hin
        · exact h
      rw [G.eval_congr (fixG σ c) (w' := w2) (fun u hu => by simp [g, hout u hu])]
      exact hc2 c hccs hin'
  · simp [qv, over, hσ0, g, hu0, wB]

variable {vs dom cs P σ}

/-- **(3a) Every support consists of constraints whose reduced form is inside.** -/
theorem fix_support_inside (hbool : ∀ u k, σ u = some k → dom u = [0, 1] ∧ k ≤ 1)
    (hcov : ∀ c ∈ cs, ∀ u ∈ c.vars, u ∈ vs)
    (hm : ∀ c ∈ cs, inside P (fixG σ c) = true → monoOK σ true c = true)
    (hsep : Separated P (cs.map (fixG σ))) {u0 : GV} (hu0 : P u0 = true) (hσ0 : σ u0 = none)
    (hout : ReducedOutsideSat vs dom cs P σ) {X : Set Nat} {S : Set G}
    (hS : IsSupport (base vs dom) prem (qv u0) X (cat cs) S) :
    ∀ c ∈ S, inside P (fixG σ c) = true :=
  fun _ hc => (gluable_fix vs dom cs P σ hbool hcov hm hsep u0 hu0 hσ0 hout).support_subset hS hc

/-- **(3b) A constraint coupled to the answer block only through certified fixed bits is not
relevant** to the exclusion of any answer set. -/
theorem fix_not_relevant (hbool : ∀ u k, σ u = some k → dom u = [0, 1] ∧ k ≤ 1)
    (hcov : ∀ c ∈ cs, ∀ u ∈ c.vars, u ∈ vs)
    (hm : ∀ c ∈ cs, inside P (fixG σ c) = true → monoOK σ true c = true)
    (hsep : Separated P (cs.map (fixG σ))) {u0 : GV} (hu0 : P u0 = true) (hσ0 : σ u0 = none)
    (hout : ReducedOutsideSat vs dom cs P σ) (X : Set Nat) {c : G}
    (hc : inside P (fixG σ c) = false) :
    ¬ Relevant (base vs dom) prem (qv u0) X (cat cs) c :=
  (gluable_fix vs dom cs P σ hbool hcov hm hsep u0 hu0 hσ0 hout).not_relevant
    (by simp [insFix, hc])

/-- **(3c) The catalogue excludes exactly what its reduced-inside constraints exclude.** -/
theorem fix_excludes_iff (hbool : ∀ u k, σ u = some k → dom u = [0, 1] ∧ k ≤ 1)
    (hcov : ∀ c ∈ cs, ∀ u ∈ c.vars, u ∈ vs)
    (hm : ∀ c ∈ cs, inside P (fixG σ c) = true → monoOK σ true c = true)
    (hsep : Separated P (cs.map (fixG σ))) {u0 : GV} (hu0 : P u0 = true) (hσ0 : σ u0 = none)
    (hout : ReducedOutsideSat vs dom cs P σ) (X : Set Nat) :
    Excludes (base vs dom) prem (qv u0) X (cat cs) ↔
      Excludes (base vs dom) prem (qv u0) X (cat (cs.filter (fun c => inside P (fixG σ c)))) := by
  have e : cat cs ∩ insFix P σ = cat (cs.filter (fun c => inside P (fixG σ c))) := by
    ext c; simp [cat, insFix, List.mem_filter]
  rw [← e]
  exact (gluable_fix vs dom cs P σ hbool hcov hm hsep u0 hu0 hσ0 hout).excludes_iff subset_rfl

end Polarity

/-! ## 6. Examples and boundary cases -/

namespace Examples

/-- Every variable Boolean. -/
def dom2 : GV → List Nat := fun _ => [0, 1]

/-- The answer block is the answer variable alone. -/
def Pans : GV → Bool := fun u => decide (u = .ans)

/-- Inside: the answer is 1. -/
def good : G := .inSet .ans [1]
/-- A remote self-contradictory constraint (on a variable, so that it is *outside*; a constant `ff`
has no variables and counts as inside). -/
def bad : G := .and (.bit (.aux 0)) (.not (.bit (.aux 0)))

def vsR : List GV := [.ans, .aux 0]
def csR : List G := [good, bad]

theorem sepR : Separated Pans csR := by
  intro c hc
  simp only [csR, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · left; intro u hu; simp [good, G.vars] at hu; subst hu; rfl
  · right; intro u hu; simp [bad, G.vars] at hu; subst hu; rfl

/-- The same through the executable check. -/
theorem sepCheckR : sepCheck csR Pans = true := by decide

theorem outR_unsat : ¬ OutsideSat vsR dom2 csR Pans := by
  rintro ⟨w, -, hc⟩
  have := hc bad (List.mem_filter.mpr ⟨by simp [csR], rfl⟩)
  simp [bad, G.eval] at this

theorem baseR_nonempty : (base vsR dom2).Nonempty :=
  ⟨fun _ => 0, fun u _ => by simp [dom2]⟩

/-- **The abstract `drop_remote_unsound`.**  In the full catalogue the remote constraint `bad` is
relevant to "no admissible situation", which holds; dropping it, the answer is determined as 1. -/
theorem drop_remote :
    Relevant (base vsR dom2) prem (qv .ans) Set.univ (cat csR) bad ∧
    fam (base vsR dom2) prem (cat csR) = ∅ ∧
    Field.Determined (fam (base vsR dom2) prem (cat [good])) (qv .ans) 1 := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨c, hc, hci, hrel⟩ :=
      (outside_relevant_iff sepR (u0 := .ans) rfl baseR_nonempty).2 outR_unsat
    simp only [csR, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact absurd hci (by decide)
    · exact hrel
  · obtain ⟨S, -, hS⟩ := outside_support outR_unsat (.ans) Set.univ
    exact excludes_univ_iff.1 (hS.2.1.mono hS.1)
  · refine determined_iff_excludes.2 ⟨⟨fun _ => 1, fun u _ => by simp [dom2], ?_⟩, ?_⟩
    · intro c hc; simp [cat] at hc; subst hc; rfl
    · intro w hw hne
      have := hw.2 good (by simp [cat])
      simp [good, G.eval, qv, prem] at this hne
      exact hne this

/-! ### The certificate cannot be dropped -/

/-- `σ` fixes the existence bit `ex 0` to 1. -/
def σE : Fixing := fun u => if u = .ex 0 then some 1 else none

/-- "if `ex 0` then the answer is 1": reads `ex 0` negatively, so `σE` is *not* certified on it. -/
def c1 : G := .or (.inSet .ans [1]) (.not (.bit (.ex 0)))
/-- "`aux 0`, and `aux 0` implies `ex 0`": couples to the answer block only through `ex 0`. -/
def c2 : G := .and (.bit (.aux 0)) (.or (.not (.bit (.aux 0))) (.bit (.ex 0)))
/-- The positive variant of `c1`, which the certificate accepts. -/
def c1' : G := .or (.inSet .ans [1]) (.bit (.ex 0))

def vsE : List GV := [.ans, .ex 0, .aux 0]

theorem c1_uncertified : monoOK σE true c1 = false := by decide
theorem c1'_certified : monoOK σE true c1' = true := by decide
theorem c2_reduced_outside : inside Pans (fixG σE c2) = false := by decide
theorem c1_reduced_inside : inside Pans (fixG σE c1) = true := by decide
theorem c1'_reduced_inside : inside Pans (fixG σE c1') = true := by decide
theorem sepE : Separated Pans ([c1, c2].map (fixG σE)) :=
  (separated_of_sepCheck (by decide)).1
theorem sepE' : Separated Pans ([c1', c2].map (fixG σE)) :=
  (separated_of_sepCheck (by decide)).1

/-- **Boundary case: without the certificate, (3) fails.**  Every other hypothesis of
`fix_not_relevant` holds, the reduced form of `c2` is outside, and yet `c2` is relevant to excluding
the answer 0: `{c1, c2}` is a support. -/
theorem uncertified_relevant :
    Relevant (base vsE dom2) prem (qv .ans) {0} (cat [c1, c2]) c2 := by
  classical
  have hex : Excludes (base vsE dom2) prem (qv .ans) {0} {c1, c2} := by
    intro w hw h0
    have h1 := hw.2 c1 (by simp)
    have h2 := hw.2 c2 (by simp)
    simp only [qv, Set.mem_singleton_iff] at h0
    simp [c1, c2, G.eval, prem, h0] at h1 h2
    omega
  refine ⟨{c1, c2}, (isSupport_iff_single (by intro c hc; simp [cat] at hc ⊢; exact hc) hex).2 ?_,
    by simp⟩
  intro p hp hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl
  · -- without c1: answer 0, ex 0 = 1, aux 0 = 1
    refine hx (fun u => if u = .ans then 0 else 1) ⟨fun u _ => ?_, fun c hc => ?_⟩ (by simp [qv])
    · by_cases h : u = .ans <;> simp [dom2, h]
    · simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
      rcases hc with ⟨rfl | rfl, h⟩
      · exact absurd rfl h
      · simp [prem, c2, G.eval]
  · -- without c2: everything 0
    refine hx (fun _ => 0) ⟨fun u _ => by simp [dom2], fun c hc => ?_⟩ (by simp [qv])
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with ⟨rfl | rfl, h⟩
    · simp [prem, c1, G.eval]
    · exact absurd rfl h

/-- **Positive control: with the certificate, (3) applies** and `c2` is not relevant to excluding
any answer set. -/
theorem certified_not_relevant (X : Set Nat) :
    ¬ Relevant (base vsE dom2) prem (qv .ans) X (cat [c1', c2]) c2 := by
  refine fix_not_relevant (vs := vsE) (dom := dom2) (cs := [c1', c2]) (P := Pans) (σ := σE)
    ?_ ?_ ?_ sepE' rfl rfl ?_ X c2_reduced_outside
  · intro u k hu
    simp only [σE] at hu
    split at hu
    · cases hu; exact ⟨rfl, by omega⟩
    · cases hu
  · decide
  · decide
  · exact ⟨fun _ => 1, fun u _ _ _ => by simp [dom2], by decide⟩

end Examples

end A005.SepSupport
