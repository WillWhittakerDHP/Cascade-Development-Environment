import Cascade.Assembly
import Organization.Grain
import Mathlib.Tactic.FinCases

/-!
# Organization.Integrated — one inference in which several organizational structures occur

The interface theorems used here are those of `Cascade.Assembly`; correspondences are
`Organization.Grain`.  The rival presentation of the same inference is `Organization.Rival`; a
family in which two perspectives are both needed, and an inference that needs an interface reused
across evidences, are `Organization.Indispensable`.

## The shared abstract example
Portions are natural numbers.  `0 = p₁` and `1 = p₂` are **named** portions of a coarse region
`R`; `3 = q` is a named portion of a second, outside organization; **every other number is an
anonymous portion of `R`'s open interior** (`Named`).  **The closed world of named portions is
itself a premise.**  Two perspectives classify the same portions — the supply
perspective `inS` and the assembly perspective `cls` — both free coordinates; a typed relation
`Cross` connects them; one relation occurrence `o` from `q` has an unsettled landing `land`; the
outside records `(readout, sbit)`; assembly is compatible, not a product.

## What is proved
1. `landing_determined`: six premises, none mentioning the landing, determine it (`p₂ ∈ S` is
   derived).  Single deletions: `drop_lic`, `drop_compat`, `drop_compatS`, `drop_outEv`,
   `drop_persp`, `drop_interior`, `drop_cross`.
2. Scope: `compatR_redundant`/`readout_free` (an idle conjunct), `cls_eliminable`,
   `one_perspective_determines` (the assembly perspective is eliminable by one fact about the supply
   perspective), `ext_row_idle` (one row of `Cross` is idle).  **This case does not show that two
   perspectives are needed** — that is `Organization.Indispensable.two_perspectives_needed`.
3. `unnamed_landing`, `unnamed_not_identified`, `unnamed_drop_witnesses`,
   `unnamed_with_interior_empty`.
4. `land_field_eq`: the landing field through `Cascade.Assembly.isurgery_field`; the surgery's
   `amalg` is read off the definition of `Γ₁` as a compatible join (it is *not* derived from
   presentation constructors; for that, see `Form.OpenGlue`).
5. Coarse grouping fabricates the "lands where it leaks" co-witness (`fine_cowitness`,
   `fine_cowitness_open`, `coarse_cowitness_of_lic`).
6. Zones: `zone_landing_determined` and `zone_drop_*`; `no_isurgery_zone`,
   `zone_no_uniform_locality` (the genuine limit: uniformity over evidences); the inference itself
   does not use the overlap (`zΓ_eq_alt`, `zone_field_via_isurgery`, `alt_agrees_at_one`,
   `alt_wrong_at_zero`).  An inference that **does** need the overlap is in
   `Organization.Indispensable`.
7. `order_fails`, `order_back_fails`: redescribing before assembling loses a determined answer.
-/

namespace Organization.Integrated
open Cascade.Answer Cascade.Family Cascade.Assembly

/-! ## The organization and the situations -/

inductive AClass where
  | body
  | liner
  | ext
  deriving DecidableEq, Repr

/-- Named portions: `0 = p₁`, `1 = p₂`, `3 = q`; every other number is anonymous. -/
abbrev Named (x : ℕ) : Prop := x = 0 ∨ x = 1 ∨ x = 3

/-- The typed relation connecting the perspectives. -/
def Cross : AClass → Bool → Prop
  | .body, _ => True
  | .liner, b => b = false
  | .ext, b => b = true

structure Sit where
  land : ℕ
  readout : ℕ
  sbit : Bool
  inS : ℕ → Bool
  cls : ℕ → AClass
  leak : ℕ → Bool

abbrev Lic (s : Sit) : Prop := s.land ≠ 3
abbrev CompatR (s : Sit) : Prop := s.readout = s.land
abbrev CompatS (s : Sit) : Prop := s.sbit = s.inS s.land
abbrev Compat (s : Sit) : Prop := CompatR s ∧ CompatS s
abbrev OutEv (s : Sit) : Prop := s.sbit = true
abbrev Persp (s : Sit) : Prop := s.inS 0 = false
abbrev Interior (s : Sit) : Prop := ∀ n, ¬ Named n → s.cls n = .liner
abbrev CrossLaw (s : Sit) : Prop := ∀ x, Cross (s.cls x) (s.inS x)

def Γ : Set Sit := {s | Lic s ∧ Compat s ∧ OutEv s ∧ Persp s ∧ Interior s ∧ CrossLaw s}

/-! ### Standard witnesses -/

def stdCls (x : ℕ) : AClass := if x = 0 ∨ x = 1 then .body else if x = 3 then .ext else .liner
def bodyAt (n : ℕ) (x : ℕ) : AClass := if x = n then .body else stdCls x
def sOf (l : List ℕ) (x : ℕ) : Bool := decide (x ∈ l)
def mk (land readout : ℕ) (sbit : Bool) (inS : ℕ → Bool) (cls : ℕ → AClass) : Sit :=
  ⟨land, readout, sbit, inS, cls, fun _ => false⟩

theorem interior_std : ∀ n, ¬ Named n → stdCls n = .liner := by
  intro n hn; simp only [Named, not_or] at hn; simp [stdCls, hn.1, hn.2.1, hn.2.2]

theorem cross_std (l : List ℕ) (hl : ∀ x ∈ l, x = 0 ∨ x = 1 ∨ x = 3) (h3 : 3 ∈ l) :
    ∀ x, Cross (stdCls x) (sOf l x) := by
  intro x
  by_cases h01 : x = 0 ∨ x = 1
  · simp [stdCls, h01, Cross]
  · by_cases h3' : x = 3
    · subst h3'; simp [stdCls, Cross, sOf, h3]
    · have hx : x ∉ l := fun hm => by rcases hl x hm with h | h | h <;> simp_all
      simp [stdCls, h01, h3', Cross, sOf, hx]

theorem cross_bodyAt (n : ℕ) (hn : ¬ Named n) (l : List ℕ) (hl : ∀ x ∈ l, x = 0 ∨ x = 1 ∨ x = 3 ∨ x = n)
    (h3 : 3 ∈ l) : ∀ x, Cross (bodyAt n x) (sOf l x) := by
  intro x
  by_cases hxn : x = n
  · subst hxn; simp [bodyAt, Cross]
  · by_cases h01 : x = 0 ∨ x = 1
    · simp [bodyAt, hxn, stdCls, h01, Cross]
    · by_cases h3' : x = 3
      · subst h3'; simp [bodyAt, hxn, stdCls, Cross, sOf, h3]
      · have hx : x ∉ l := fun hm => by rcases hl x hm with h | h | h | h <;> simp_all
        simp [bodyAt, hxn, stdCls, h01, h3', Cross, sOf, hx]

/-! ## 1–2. The conclusion and the necessity of each premise -/

/-- The core inference, separated from the assembly. -/
theorem land_eq_of {s : Sit} (hl : Lic s) (hp : Persp s) (hi : Interior s) (hx : CrossLaw s)
    (hS : s.inS s.land = true) : s.land = 1 := by
  by_cases hn : Named s.land
  · rcases hn with h | h | h
    · rw [h, hp] at hS; exact absurd hS (by decide)
    · exact h
    · exact absurd h hl
  · have hc := hx s.land
    rw [hi _ hn] at hc
    simp only [Cross] at hc
    rw [hc] at hS; exact absurd hS (by decide)

theorem landing_eq {s : Sit} (h : s ∈ Γ) : s.land = 1 := by
  obtain ⟨hl, ⟨-, hc⟩, ho, hp, hi, hx⟩ := h
  exact land_eq_of hl hp hi hx (hc ▸ ho)

/-- The base witness: lands on `p₂`, supply-incident. -/
def base : Sit := mk 1 1 true (sOf [1, 3]) stdCls

theorem base_mem : base ∈ Γ :=
  ⟨by decide, ⟨rfl, rfl⟩, rfl, rfl, interior_std, cross_std _ (by decide) (by decide)⟩

/-- **The landing is determined** although no premise mentions it. -/
theorem landing_determined : Field.Determined Γ Sit.land 1 :=
  ⟨⟨base, base_mem⟩, fun _ h => landing_eq h⟩

theorem und {Γ' : Set Sit} {s₁ s₂ : Sit} (h₁ : s₁ ∈ Γ') (h₂ : s₂ ∈ Γ') (hne : s₁.land ≠ s₂.land) :
    Field.Underdetermined Γ' Sit.land := ⟨s₁, h₁, s₂, h₂, hne⟩

theorem drop_lic :
    Field.Underdetermined {s | Compat s ∧ OutEv s ∧ Persp s ∧ Interior s ∧ CrossLaw s} Sit.land :=
  und (s₁ := base) (s₂ := mk 3 3 true (sOf [1, 3]) stdCls)
    ⟨⟨rfl, rfl⟩, rfl, rfl, interior_std, cross_std _ (by decide) (by decide)⟩
    ⟨⟨rfl, rfl⟩, rfl, rfl, interior_std, cross_std _ (by decide) (by decide)⟩ (by decide)

/-- Dropping compatibility is assembling by the independent product. -/
theorem drop_compat :
    Field.Underdetermined {s | Lic s ∧ OutEv s ∧ Persp s ∧ Interior s ∧ CrossLaw s} Sit.land :=
  und (s₁ := base) (s₂ := mk 0 1 true (sOf [1, 3]) stdCls)
    ⟨by decide, rfl, rfl, interior_std, cross_std _ (by decide) (by decide)⟩
    ⟨by decide, rfl, rfl, interior_std, cross_std _ (by decide) (by decide)⟩ (by decide)

theorem drop_outEv :
    Field.Underdetermined {s | Lic s ∧ Compat s ∧ Persp s ∧ Interior s ∧ CrossLaw s} Sit.land :=
  und (s₁ := base) (s₂ := mk 0 0 false (sOf [1, 3]) stdCls)
    ⟨by decide, ⟨rfl, rfl⟩, rfl, interior_std, cross_std _ (by decide) (by decide)⟩
    ⟨by decide, ⟨rfl, rfl⟩, rfl, interior_std, cross_std _ (by decide) (by decide)⟩ (by decide)

theorem drop_persp :
    Field.Underdetermined {s | Lic s ∧ Compat s ∧ OutEv s ∧ Interior s ∧ CrossLaw s} Sit.land :=
  und (s₁ := base) (s₂ := mk 0 0 true (sOf [0, 1, 3]) stdCls)
    ⟨by decide, ⟨rfl, rfl⟩, rfl, interior_std, cross_std _ (by decide) (by decide)⟩
    ⟨by decide, ⟨rfl, rfl⟩, rfl, interior_std, cross_std _ (by decide) (by decide)⟩ (by decide)

/-- Dropping the supplied law about the open interior: an anonymous portion (`2`) of body class in
`S` receives the landing. -/
theorem drop_interior :
    Field.Underdetermined {s | Lic s ∧ Compat s ∧ OutEv s ∧ Persp s ∧ CrossLaw s} Sit.land :=
  und (s₁ := base) (s₂ := mk 2 2 true (sOf [1, 2, 3]) (bodyAt 2))
    ⟨by decide, ⟨rfl, rfl⟩, rfl, rfl, cross_std _ (by decide) (by decide)⟩
    ⟨by decide, ⟨rfl, rfl⟩, rfl, rfl, cross_bodyAt 2 (by decide) _ (by decide) (by decide)⟩
    (by decide)

theorem drop_cross :
    Field.Underdetermined {s | Lic s ∧ Compat s ∧ OutEv s ∧ Persp s ∧ Interior s} Sit.land :=
  und (s₁ := base) (s₂ := mk 2 2 true (sOf [1, 2, 3]) stdCls)
    ⟨by decide, ⟨rfl, rfl⟩, rfl, rfl, interior_std⟩ ⟨by decide, ⟨rfl, rfl⟩, rfl, rfl, interior_std⟩
    (by decide)

/-! ### The bundled premise `Compat` -/

/-- **`CompatR` is redundant**: without `readout = land` the landing is still determined. -/
theorem compatR_redundant :
    Field.Determined {s | Lic s ∧ CompatS s ∧ OutEv s ∧ Persp s ∧ Interior s ∧ CrossLaw s}
      Sit.land 1 := by
  refine ⟨⟨base, base_mem.1, base_mem.2.1.2, base_mem.2.2⟩, fun s hs => ?_⟩
  obtain ⟨hl, hc, ho, hp, hi, hx⟩ := hs
  exact land_eq_of hl hp hi hx (hc ▸ ho)

/-- The recorded endpoint is constrained by no evidence: without `CompatR`, readout `7` is admitted. -/
theorem readout_free : (⟨1, 7, true, sOf [1, 3], stdCls, fun _ => false⟩ : Sit) ∈
    {s | Lic s ∧ CompatS s ∧ OutEv s ∧ Persp s ∧ Interior s ∧ CrossLaw s} :=
  ⟨by decide, rfl, rfl, rfl, interior_std, cross_std _ (by decide) (by decide)⟩

/-- **`CompatS` is necessary.** -/
theorem drop_compatS :
    Field.Underdetermined {s | Lic s ∧ CompatR s ∧ OutEv s ∧ Persp s ∧ Interior s ∧ CrossLaw s}
      Sit.land :=
  und (s₁ := base) (s₂ := mk 0 0 true (sOf [1, 3]) stdCls)
    ⟨by decide, rfl, rfl, rfl, interior_std, cross_std _ (by decide) (by decide)⟩
    ⟨by decide, rfl, rfl, rfl, interior_std, cross_std _ (by decide) (by decide)⟩ (by decide)

/-! ### The assembly perspective is eliminable -/

theorem cls_eliminable (inS : ℕ → Bool) :
    (∃ c : ℕ → AClass, (∀ n, ¬ Named n → c n = .liner) ∧ ∀ x, Cross (c x) (inS x)) ↔
      ∀ n, ¬ Named n → inS n = false := by
  constructor
  · rintro ⟨c, hi, hx⟩ n hn
    have := hx n; rw [hi n hn] at this; exact this
  · intro h
    refine ⟨fun n => if Named n then .body else .liner, fun n hn => by simp [hn], fun x => ?_⟩
    by_cases hx : Named x
    · simp [hx, Cross]
    · simp only [hx, if_false, Cross]; exact h x hx

/-- One perspective and one fact about it. -/
def ΓS : Set Sit :=
  {s | Lic s ∧ Compat s ∧ OutEv s ∧ Persp s ∧ ∀ n, ¬ Named n → s.inS n = false}

theorem Γ_sub_ΓS : Γ ⊆ ΓS := fun s ⟨hl, hc, ho, hp, hi, hx⟩ =>
  ⟨hl, hc, ho, hp, (cls_eliminable s.inS).1 ⟨s.cls, hi, hx⟩⟩

theorem one_perspective_determines : Field.Determined ΓS Sit.land 1 := by
  refine ⟨⟨base, Γ_sub_ΓS base_mem⟩, fun s hs => ?_⟩
  obtain ⟨hl, ⟨-, hc⟩, ho, hp, ha⟩ := hs
  have hS : s.inS s.land = true := hc ▸ ho
  by_cases hn : Named s.land
  · rcases hn with h | h | h
    · rw [h, hp] at hS; exact absurd hS (by decide)
    · exact h
    · exact absurd h hl
  · rw [ha _ hn] at hS; exact absurd hS (by decide)

/-- The typed relation with its exterior row weakened to `True`. -/
def Cross' : AClass → Bool → Prop
  | .liner, b => b = false
  | _, _ => True

/-- **The exterior row of `Cross` is idle.** -/
theorem ext_row_idle :
    Field.Determined {s | Lic s ∧ Compat s ∧ OutEv s ∧ Persp s ∧ Interior s ∧
      ∀ x, Cross' (s.cls x) (s.inS x)} Sit.land 1 := by
  refine ⟨⟨base, base_mem.1, base_mem.2.1, base_mem.2.2.1, base_mem.2.2.2.1, base_mem.2.2.2.2.1,
    fun x => ?_⟩, fun s hs => ?_⟩
  · have := base_mem.2.2.2.2.2 x
    revert this; cases base.cls x <;> simp [Cross, Cross']
  · obtain ⟨hl, ⟨-, hc⟩, ho, hp, hi, hx⟩ := hs
    have hS : s.inS s.land = true := hc ▸ ho
    by_cases hn : Named s.land
    · rcases hn with h | h | h
      · rw [h, hp] at hS; exact absurd hS (by decide)
      · exact h
      · exact absurd h hl
    · have := hx s.land; rw [hi _ hn] at this; simp only [Cross'] at this
      rw [this] at hS; exact absurd hS (by decide)

/-! ## 3. An unnamed landing, inferred but not identified -/

abbrev PerspB (s : Sit) : Prop := s.inS 1 = false

def Γu : Set Sit := {s | Lic s ∧ Compat s ∧ OutEv s ∧ Persp s ∧ PerspB s}

/-- **The landing is an anonymous portion of the open interior.** -/
theorem unnamed_landing : ∀ s ∈ Γu, ¬ Named s.land := by
  rintro s ⟨hl, ⟨-, hc⟩, ho, hp, hq⟩ hn
  have hS : s.inS s.land = true := hc ▸ ho
  rcases hn with h | h | h
  · rw [h, hp] at hS; exact absurd hS (by decide)
  · rw [h, hq] at hS; exact absurd hS (by decide)
  · exact hl h

/-- …but which anonymous portion is open: `2` and `4` are both admitted. -/
theorem unnamed_not_identified : Field.Underdetermined Γu Sit.land :=
  und (s₁ := mk 2 2 true (sOf [2]) stdCls) (s₂ := mk 4 4 true (sOf [4]) stdCls)
    ⟨by decide, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩ ⟨by decide, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩ (by decide)

/-- Deletion witnesses for the unnamed-landing inference: with any one premise removed, a
situation satisfying the other four lands on a **named** portion. -/
theorem unnamed_drop_witnesses :
    (Named (mk 1 1 true (sOf [1]) stdCls).land ∧ Lic (mk 1 1 true (sOf [1]) stdCls) ∧
        Compat (mk 1 1 true (sOf [1]) stdCls) ∧ OutEv (mk 1 1 true (sOf [1]) stdCls) ∧
        Persp (mk 1 1 true (sOf [1]) stdCls)) ∧
      (Named (mk 0 0 true (sOf [0]) stdCls).land ∧ Lic (mk 0 0 true (sOf [0]) stdCls) ∧
        Compat (mk 0 0 true (sOf [0]) stdCls) ∧ OutEv (mk 0 0 true (sOf [0]) stdCls) ∧
        PerspB (mk 0 0 true (sOf [0]) stdCls)) ∧
      (Named (mk 3 3 true (sOf [3]) stdCls).land ∧ Compat (mk 3 3 true (sOf [3]) stdCls) ∧
        OutEv (mk 3 3 true (sOf [3]) stdCls) ∧ Persp (mk 3 3 true (sOf [3]) stdCls) ∧
        PerspB (mk 3 3 true (sOf [3]) stdCls)) ∧
      (Named (mk 0 0 false (sOf []) stdCls).land ∧ Lic (mk 0 0 false (sOf []) stdCls) ∧
        Compat (mk 0 0 false (sOf []) stdCls) ∧ Persp (mk 0 0 false (sOf []) stdCls) ∧
        PerspB (mk 0 0 false (sOf []) stdCls)) ∧
      (Named (mk 0 2 true (sOf [2]) stdCls).land ∧ Lic (mk 0 2 true (sOf [2]) stdCls) ∧
        OutEv (mk 0 2 true (sOf [2]) stdCls) ∧ Persp (mk 0 2 true (sOf [2]) stdCls) ∧
        PerspB (mk 0 2 true (sOf [2]) stdCls)) := by
  refine ⟨⟨Or.inr (Or.inl rfl), by decide, ⟨rfl, rfl⟩, rfl, rfl⟩,
    ⟨Or.inl rfl, by decide, ⟨rfl, rfl⟩, rfl, rfl⟩,
    ⟨Or.inr (Or.inr rfl), ⟨rfl, rfl⟩, rfl, rfl, rfl⟩,
    ⟨Or.inl rfl, by decide, ⟨rfl, rfl⟩, rfl, rfl⟩,
    ⟨Or.inl rfl, by decide, rfl, rfl, rfl⟩⟩

/-- **Inconsistency is reported as no admissible situation**: with the interior law and the cross
relation added, nothing remains. -/
theorem unnamed_with_interior_empty :
    {s | s ∈ Γu ∧ Interior s ∧ CrossLaw s} = (∅ : Set Sit) := by
  ext s; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hu, hi, hx⟩
  have hn := unnamed_landing s hu
  obtain ⟨hl, ⟨-, hc⟩, ho, hp, hq⟩ := hu
  have := land_eq_of hl hp hi hx (hc ▸ ho)
  exact hn (Or.inr (Or.inl this))

/-! ## 4. The landing field through the interface -/

/-- The inside part of a situation. -/
abbrev Inside := ℕ × (ℕ → Bool) × (ℕ → AClass) × (ℕ → Bool)

/-- Everything but the outside evidence. -/
def Γ₁ : Set Sit := {s | Lic s ∧ Compat s ∧ Persp s ∧ Interior s ∧ CrossLaw s}

/-- The surgery on `Γ₁`: inside part, outside record, glued along the interface value
`(landing, its supply membership)`.  `amalg` holds because `Γ₁` is a compatible join. -/
def surg : ISurgery Γ₁ Inside (ℕ × Bool) (ℕ × Bool) where
  ins s := (s.land, s.inS, s.cls, s.leak)
  out s := (s.readout, s.sbit)
  ι x := (x.1, x.2.1 x.1)
  κ y := y
  glue x y := ⟨x.1, y.1, y.2, x.2.1, x.2.2.1, x.2.2.2⟩
  ins_glue _ _ := rfl
  out_glue _ _ := rfl
  compat _ h := Prod.ext h.2.1.1.symm h.2.1.2.symm
  amalg m hm m' hm' he := by
    have h1 : m.land = m'.readout := congrArg Prod.fst he
    have h2 : m.inS m.land = m'.sbit := congrArg Prod.snd he
    exact ⟨hm.1, ⟨h1.symm, h2.symm⟩, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2⟩

theorem restrict_eq_Γ : restrict Γ₁ (fun s => True ∧ (surg.out s).2 = true) = Γ := by
  ext s; constructor
  · rintro ⟨h, -, ho⟩; exact ⟨h.1, h.2.1, ho, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  · intro h; exact ⟨⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩, trivial, h.2.2.1⟩

/-- **The landing field through the interface**: `isurgery_field` rewrites the field as a union
over allowed interface values, which is evaluated to `{p₂}` (by the core case split). -/
theorem land_field_eq : Field Γ Sit.land = {1} := by
  have h := isurgery_field surg Prod.fst (fun _ => True) (fun y => y.2 = true)
  rw [restrict_eq_Γ] at h
  have e : (Prod.fst ∘ surg.ins) = Sit.land := rfl
  rw [e] at h
  rw [h]
  ext a
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, exists_prop, Set.mem_singleton_iff,
    Cascade.Answer.Field, Set.mem_image, restrict]
  constructor
  · rintro ⟨v, ⟨m, -, hr, rfl⟩, s, ⟨hs, -, hsv⟩, rfl⟩
    have hS : s.inS s.land = true := by
      have := congrArg Prod.snd hsv; simp only [surg] at this hr; rw [this]; exact hr
    exact land_eq_of hs.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2 hS
  · rintro rfl
    have hb1 : base ∈ Γ₁ := ⟨base_mem.1, base_mem.2.1, base_mem.2.2.2.1, base_mem.2.2.2.2.1,
      base_mem.2.2.2.2.2⟩
    exact ⟨(1, true), ⟨base, hb1, rfl, rfl⟩, base, ⟨hb1, trivial, rfl⟩, rfl⟩

/-! ## 5. Coarse grouping and the co-witness, through `Organization.Grain` -/

/-- The coarse description: portions of `R` (`true`) and of the outside (`false`). -/
def toR (x : ℕ) (c : Bool) : Prop := c = decide (x ≠ 3)

theorem toR_covers : Organization.Grain.Covers toR := fun x => ⟨_, rfl⟩

abbrev leakP (s : Sit) (x : ℕ) : Prop := s.leak x = true
abbrev landP (s : Sit) (x : ℕ) : Prop := s.land = x

def CoWit (s : Sit) : Prop := ∃ x, leakP s x ∧ landP s x
def CoarseCo (s : Sit) : Prop :=
  ∃ c, Organization.Grain.coarsen toR (leakP s) c ∧ Organization.Grain.coarsen toR (landP s) c
def FineLeak (s : Sit) : Prop := s.leak 1 = true
def CoarseLeak (s : Sit) : Prop := Organization.Grain.coarsen toR (leakP s) true

/-- A fine co-witness gives a coarse one (`Organization.Grain.co_fine_to_coarse`, reused). -/
theorem coarse_of_fine (s : Sit) : CoWit s → CoarseCo s :=
  Organization.Grain.co_fine_to_coarse (Organization.Grain.coarsen_exT _ _) (Organization.Grain.coarsen_exT _ _)
    toR_covers

theorem fine_cowitness : ∀ s ∈ restrict Γ FineLeak, CoWit s :=
  fun s ⟨h, hf⟩ => ⟨1, hf, landing_eq h⟩

/-- Under coarse leak evidence the fine co-witness is open. -/
theorem fine_cowitness_open :
    ∃ s₁ ∈ restrict Γ CoarseLeak, ∃ s₂ ∈ restrict Γ CoarseLeak, CoWit s₁ ∧ ¬ CoWit s₂ := by
  let s₁ : Sit := ⟨1, 1, true, sOf [1, 3], stdCls, fun x => decide (x = 1)⟩
  let s₂ : Sit := ⟨1, 1, true, sOf [1, 3], stdCls, fun x => decide (x = 0)⟩
  have m₁ : s₁ ∈ Γ :=
    ⟨by decide, ⟨rfl, rfl⟩, rfl, rfl, interior_std, cross_std _ (by decide) (by decide)⟩
  have m₂ : s₂ ∈ Γ :=
    ⟨by decide, ⟨rfl, rfl⟩, rfl, rfl, interior_std, cross_std _ (by decide) (by decide)⟩
  refine ⟨s₁, ⟨m₁, 1, rfl, by decide⟩, s₂, ⟨m₂, 0, rfl, by decide⟩, ⟨1, by decide, rfl⟩, ?_⟩
  rintro ⟨x, hx, hl⟩
  have : x = 1 := hl.symm
  subst this; exact absurd hx (by decide)

/-- The coarse co-witness follows from coarse leak evidence and licensing. -/
theorem coarse_cowitness_of_lic : ∀ s ∈ restrict Γ CoarseLeak, CoarseCo s := by
  rintro s ⟨h, hc⟩
  refine ⟨true, hc, s.land, ?_, rfl⟩
  show true = decide (s.land ≠ 3)
  simp [h.1]

/-! ## 6. A second structure: overlapping zones at the interface -/

/-- Zones recorded by the outside: `0 = {p₁, p₂}`, `1 = {p₂} ∪ anonymous interior`, `2 = {q}`. -/
def zoneK (x : ℕ) (z : Fin 3) : Prop :=
  (z = 0 ∧ (x = 0 ∨ x = 1)) ∨ (z = 1 ∧ (x = 1 ∨ ¬ Named x)) ∨ (z = 2 ∧ x = 3)

theorem zone_not_difunctional : ¬ Difunctional zoneK := by
  intro hd
  have := hd 0 1 0 1 (Or.inl ⟨rfl, Or.inl rfl⟩) (Or.inl ⟨rfl, Or.inr rfl⟩)
    (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))
  rcases this with ⟨h1, -⟩ | ⟨-, h2⟩ | ⟨h1, -⟩
  · exact absurd h1 (by decide)
  · rcases h2 with h2 | h2
    · exact absurd h2 (by decide)
    · exact h2 (Or.inl rfl)
  · exact absurd h1 (by decide)

theorem zone_not_eqRep : ¬ EqRep zoneK := fun h => zone_not_difunctional ((eqRep_iff_difunctional _).1 h)

/-- The zone family of pairs (landing, recorded zone). -/
def Γz : Set (ℕ × Fin 3) := {p | zoneK p.1 p.2}

/-- **No interface surgery with single interface values exists for the prior zone family** of
(landing, zone) pairs, for any interface type, when the inside part is the landing and the outside
part the zone.  (A statement about the prior `Γz`; see `zone_no_uniform_locality` and §6b.) -/
theorem no_isurgery_zone {I : Type} :
    ¬ ∃ S : ISurgery Γz ℕ (Fin 3) I, (∀ m, S.ins m = m.1) ∧ ∀ m, S.out m = m.2 := by
  rintro ⟨S, hin, hout⟩
  have hglue : ∀ x z, S.glue x z = (x, z) := fun x z =>
    Prod.ext ((hin _).symm.trans (S.ins_glue x z)) ((hout _).symm.trans (S.out_glue x z))
  have fwd : ∀ x z, zoneK x z → S.ι x = S.κ z := fun x z h => by
    have := S.compat (x, z) h; rw [hin, hout] at this; exact this
  have bwd : ∀ x z x₀ z₀, zoneK x z₀ → zoneK x₀ z → S.ι x = S.κ z → zoneK x z := by
    intro x z x₀ z₀ h₁ h₂ he
    have := S.amalg (x, z₀) h₁ (x₀, z) h₂ (by rw [hin, hout]; exact he)
    rw [hin, hout, hglue] at this; exact this
  have e₀₀ := fwd 0 0 (Or.inl ⟨rfl, Or.inl rfl⟩)
  have e₁₀ := fwd 1 0 (Or.inl ⟨rfl, Or.inr rfl⟩)
  have e₁₁ := fwd 1 1 (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))
  have h01 := bwd 0 1 1 0 (Or.inl ⟨rfl, Or.inl rfl⟩) (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))
    (e₀₀.trans (e₁₀.symm.trans e₁₁))
  rcases h01 with ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
  · exact absurd h (by decide)
  · rcases h with h | h
    · exact absurd h (by decide)
    · exact h (Or.inl rfl)
  · exact absurd h (by decide)

structure ZSit where
  land : ℕ
  zone : Fin 3
  sbit : Bool
  inS : ℕ → Bool
  cls : ℕ → AClass

abbrev CompatZ (s : ZSit) : Prop := zoneK s.land s.zone ∧ s.sbit = s.inS s.land
abbrev ZoneEv (s : ZSit) : Prop := s.zone = 1
abbrev OutEvZ (s : ZSit) : Prop := s.sbit = true
abbrev InteriorZ (s : ZSit) : Prop := ∀ n, ¬ Named n → s.cls n = .liner
abbrev CrossZ (s : ZSit) : Prop := ∀ x, Cross (s.cls x) (s.inS x)

def ZΓ : Set ZSit := {s | CompatZ s ∧ ZoneEv s ∧ OutEvZ s ∧ InteriorZ s ∧ CrossZ s}

def zmk (land : ℕ) (zone : Fin 3) (sbit : Bool) (inS : ℕ → Bool) (cls : ℕ → AClass) : ZSit :=
  ⟨land, zone, sbit, inS, cls⟩

theorem zone_land_eq {s : ZSit} (h : s ∈ ZΓ) : s.land = 1 := by
  obtain ⟨⟨hk, hc⟩, hz, ho, hi, hx⟩ := h
  have hS : s.inS s.land = true := hc ▸ ho
  rw [hz] at hk
  rcases hk with ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
  · exact absurd h (by decide)
  · rcases h with h | h
    · exact h
    · have hc' := hx s.land
      rw [hi _ h] at hc'; simp only [Cross] at hc'
      rw [hc'] at hS; exact absurd hS (by decide)
  · exact absurd h (by decide)

def zbase : ZSit := zmk 1 1 true (sOf [1, 3]) stdCls

theorem zbase_mem : zbase ∈ ZΓ :=
  ⟨⟨Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩), rfl⟩, rfl, rfl, interior_std,
    cross_std _ (by decide) (by decide)⟩

/-- **The inference survives the zone interface.** -/
theorem zone_landing_determined : Field.Determined ZΓ ZSit.land 1 :=
  ⟨⟨zbase, zbase_mem⟩, fun _ h => zone_land_eq h⟩

theorem zund {Γ' : Set ZSit} {s₁ s₂ : ZSit} (h₁ : s₁ ∈ Γ') (h₂ : s₂ ∈ Γ') (hne : s₁.land ≠ s₂.land) :
    Field.Underdetermined Γ' ZSit.land := ⟨s₁, h₁, s₂, h₂, hne⟩

theorem zone_drop_zoneEv :
    Field.Underdetermined {s | CompatZ s ∧ OutEvZ s ∧ InteriorZ s ∧ CrossZ s} ZSit.land :=
  zund (s₁ := zbase) (s₂ := zmk 0 0 true (sOf [0, 1, 3]) stdCls)
    ⟨zbase_mem.1, rfl, interior_std, cross_std _ (by decide) (by decide)⟩
    ⟨⟨Or.inl ⟨rfl, Or.inl rfl⟩, rfl⟩, rfl, interior_std, cross_std _ (by decide) (by decide)⟩
    (by decide)

theorem zone_drop_compat :
    Field.Underdetermined {s | ZoneEv s ∧ OutEvZ s ∧ InteriorZ s ∧ CrossZ s} ZSit.land :=
  zund (s₁ := zbase) (s₂ := zmk 0 1 true (sOf [1, 3]) stdCls)
    ⟨rfl, rfl, interior_std, cross_std _ (by decide) (by decide)⟩
    ⟨rfl, rfl, interior_std, cross_std _ (by decide) (by decide)⟩ (by decide)

theorem zone_drop_outEv :
    Field.Underdetermined {s | CompatZ s ∧ ZoneEv s ∧ InteriorZ s ∧ CrossZ s} ZSit.land :=
  zund (s₁ := zbase) (s₂ := zmk 2 1 false (sOf [1, 3]) stdCls)
    ⟨zbase_mem.1, rfl, interior_std, cross_std _ (by decide) (by decide)⟩
    ⟨⟨Or.inr (Or.inl ⟨rfl, Or.inr (by decide)⟩), rfl⟩, rfl, interior_std,
      cross_std _ (by decide) (by decide)⟩ (by decide)

theorem zone_drop_interior :
    Field.Underdetermined {s | CompatZ s ∧ ZoneEv s ∧ OutEvZ s ∧ CrossZ s} ZSit.land :=
  zund (s₁ := zbase) (s₂ := zmk 2 1 true (sOf [1, 2, 3]) (bodyAt 2))
    ⟨zbase_mem.1, rfl, rfl, cross_std _ (by decide) (by decide)⟩
    ⟨⟨Or.inr (Or.inl ⟨rfl, Or.inr (by decide)⟩), rfl⟩, rfl, rfl,
      cross_bodyAt 2 (by decide) _ (by decide) (by decide)⟩ (by decide)

theorem zone_drop_cross :
    Field.Underdetermined {s | CompatZ s ∧ ZoneEv s ∧ OutEvZ s ∧ InteriorZ s} ZSit.land :=
  zund (s₁ := zbase) (s₂ := zmk 2 1 true (sOf [1, 2, 3]) stdCls)
    ⟨zbase_mem.1, rfl, rfl, interior_std⟩
    ⟨⟨Or.inr (Or.inl ⟨rfl, Or.inr (by decide)⟩), rfl⟩, rfl, rfl, interior_std⟩ (by decide)

/-! ## 6b. What the zone limit is

The inference above runs on the posterior `ZΓ`, which fixes `zone = 1`; the overlap at `p₂` is
idle there: the same field is computed through a difunctional zone relation (`zoneK'` to
`zone_field_via_isurgery`).  The genuine limit
is uniformity over evidences (`zone_no_uniform_locality`), and the difunctional alternative is
wrong at the evidence this inference does not use (`alt_wrong_at_zero`). -/

/-- A difunctional zone relation: each portion in exactly one zone (zone `0 = {p₁}`). -/
def zoneK' (x : ℕ) (z : Fin 3) : Prop :=
  (z = 0 ∧ x = 0) ∨ (z = 1 ∧ (x = 1 ∨ ¬ Named x)) ∨ (z = 2 ∧ x = 3)

def zoneOf (x : ℕ) : Fin 3 := if x = 0 then 0 else if x = 3 then 2 else 1

theorem zoneK'_iff (x : ℕ) (z : Fin 3) : zoneK' x z ↔ zoneOf x = z := by
  unfold zoneK' zoneOf Named
  by_cases h0 : x = 0
  · subst h0; fin_cases z <;> simp
  · by_cases h3 : x = 3
    · subst h3; fin_cases z <;> simp
    · by_cases h1 : x = 1
      · subst h1; fin_cases z <;> simp
      · fin_cases z <;> simp [h0, h1, h3]

theorem alt_eqRep : EqRep zoneK' := ⟨Fin 3, zoneOf, id, fun x z => zoneK'_iff x z⟩

theorem alt_difunctional : Difunctional zoneK' := (eqRep_iff_difunctional _).1 alt_eqRep

def ZΓ' : Set ZSit :=
  {s | (zoneK' s.land s.zone ∧ s.sbit = s.inS s.land) ∧ ZoneEv s ∧ OutEvZ s ∧ InteriorZ s ∧ CrossZ s}

/-- **The inference's family does not see the overlap**: `ZΓ = ZΓ'`. -/
theorem zΓ_eq_alt : ZΓ = ZΓ' := by
  ext s
  simp only [ZΓ, ZΓ', Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨hk, hc⟩, hz, rest⟩
    refine ⟨⟨?_, hc⟩, hz, rest⟩
    rw [hz] at hk ⊢
    rcases hk with ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
    · exact absurd h (by decide)
    · exact Or.inr (Or.inl ⟨rfl, h⟩)
    · exact absurd h (by decide)
  · rintro ⟨⟨hk, hc⟩, hz, rest⟩
    refine ⟨⟨?_, hc⟩, hz, rest⟩
    rw [hz] at hk ⊢
    rcases hk with ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
    · exact absurd h (by decide)
    · exact Or.inr (Or.inl ⟨rfl, h⟩)
    · exact absurd h (by decide)

/-- The pre-evidence family of the difunctional presentation. -/
def ZΓ₁' : Set ZSit := {s | (zoneK' s.land s.zone ∧ s.sbit = s.inS s.land) ∧ InteriorZ s ∧ CrossZ s}

abbrev ZIn := ℕ × (ℕ → Bool) × (ℕ → AClass)

/-- A single-valued interface surgery on the zone situations themselves. -/
def zsurg' : ISurgery ZΓ₁' ZIn (Fin 3 × Bool) (Fin 3 × Bool) where
  ins s := (s.land, s.inS, s.cls)
  out s := (s.zone, s.sbit)
  ι x := (zoneOf x.1, x.2.1 x.1)
  κ y := y
  glue x y := ⟨x.1, y.1, y.2, x.2.1, x.2.2⟩
  ins_glue _ _ := rfl
  out_glue _ _ := rfl
  compat m hm := Prod.ext ((zoneK'_iff _ _).1 hm.1.1) hm.1.2.symm
  amalg m hm m' hm' he := by
    have h1 : zoneOf m.land = m'.zone := congrArg Prod.fst he
    have h2 : m.inS m.land = m'.sbit := congrArg Prod.snd he
    exact ⟨⟨(zoneK'_iff _ _).2 h1, h2.symm⟩, hm.2.1, hm.2.2⟩

theorem restrict_zΓ : restrict ZΓ₁' (fun s => True ∧ (zsurg'.out s).1 = 1 ∧ (zsurg'.out s).2 = true)
    = ZΓ := by
  rw [zΓ_eq_alt]
  ext s; constructor
  · rintro ⟨⟨hc, hi, hx⟩, -, hz, ho⟩; exact ⟨hc, hz, ho, hi, hx⟩
  · rintro ⟨hc, hz, ho, hi, hx⟩; exact ⟨⟨hc, hi, hx⟩, trivial, hz, ho⟩

/-- **The zone landing field, computed through a single-valued interface.** -/
theorem zone_field_via_isurgery : Field ZΓ ZSit.land = {1} := by
  have h := isurgery_field zsurg' Prod.fst (fun _ => True) (fun y => y.1 = 1 ∧ y.2 = true)
  rw [restrict_zΓ] at h
  have e : (Prod.fst ∘ zsurg'.ins) = ZSit.land := rfl
  rw [e] at h
  rw [h]
  ext a
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, exists_prop, Set.mem_singleton_iff,
    Cascade.Answer.Field, Set.mem_image, restrict]
  constructor
  · rintro ⟨v, ⟨m, -, ⟨hz, hb⟩, rfl⟩, s, ⟨hs, -, hsv⟩, rfl⟩
    have hzo : zoneOf s.land = 1 := by
      have := congrArg Prod.fst hsv; simp only [zsurg'] at this hz; rw [this]; exact hz
    have hS : s.inS s.land = true := by
      have := congrArg Prod.snd hsv; simp only [zsurg'] at this hb; rw [this]; exact hb
    have hk : zoneK s.land 1 := by
      have := (zoneK'_iff s.land 1).2 hzo
      rcases this with ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
      · exact absurd h (by decide)
      · exact Or.inr (Or.inl ⟨rfl, h⟩)
      · exact absurd h (by decide)
    exact zone_land_eq (s := ⟨s.land, 1, true, s.inS, s.cls⟩) ⟨⟨hk, hS.symm⟩, rfl, rfl, hs.2.1, hs.2.2⟩
  · rintro rfl
    have hb : zbase ∈ ZΓ₁' := by
      have := zΓ_eq_alt ▸ zbase_mem
      exact ⟨this.1, this.2.2.2.1, this.2.2.2.2⟩
    exact ⟨((1 : Fin 3), true), ⟨zbase, hb, ⟨rfl, rfl⟩, rfl⟩, zbase, ⟨hb, trivial, rfl⟩, rfl⟩

/-- The zone family under evidence "the recorded zone is `e`", with the overlapping zones, and with
the difunctional alternative. -/
def ZΓe (e : Fin 3) : Set ZSit := {s | CompatZ s ∧ s.zone = e ∧ OutEvZ s ∧ InteriorZ s ∧ CrossZ s}
def ZΓe' (e : Fin 3) : Set ZSit :=
  {s | (zoneK' s.land s.zone ∧ s.sbit = s.inS s.land) ∧ s.zone = e ∧ OutEvZ s ∧ InteriorZ s ∧ CrossZ s}

/-- The difunctional alternative agrees at the evidence the inference uses… -/
theorem alt_agrees_at_one : ZΓe 1 = ZΓe' 1 := zΓ_eq_alt

/-- …and is wrong at zone `0`, where `p₂` is a possible landing that it excludes. -/
theorem alt_wrong_at_zero :
    (1 : ℕ) ∈ Field (ZΓe 0) ZSit.land ∧ (1 : ℕ) ∉ Field (ZΓe' 0) ZSit.land := by
  refine ⟨⟨zmk 1 0 true (sOf [1, 3]) stdCls, ⟨⟨Or.inl ⟨rfl, Or.inr rfl⟩, rfl⟩, rfl, rfl,
    interior_std, cross_std _ (by decide) (by decide)⟩, rfl⟩, ?_⟩
  rintro ⟨s, ⟨⟨hk, -⟩, hz, -⟩, hl⟩
  rw [hz] at hk
  rcases hk with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · rw [hl] at h; exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-- **The genuine limit: no single-valued readout gives interface locality uniformly over
evidences** for the prior zone family (through `fieldEq_iff_amalg`). -/
theorem zone_no_uniform_locality {I : Type} :
    ¬ ∃ S : PreSurgery Γz ℕ (Fin 3) I, (∀ m, S.ins m = m.1) ∧ (∀ m, S.out m = m.2) ∧
      ∀ i o, FieldEq S i o := by
  rintro ⟨S, hin, hout, hF⟩
  have hA := (fieldEq_iff_amalg S).1 hF
  have fwd : ∀ x z, zoneK x z → S.ι x = S.κ z := fun x z h => by
    have := S.compat (x, z) h; rw [hin, hout] at this; exact this
  have bwd : ∀ x z x₀ z₀, zoneK x z₀ → zoneK x₀ z → S.ι x = S.κ z → zoneK x z := by
    intro x z x₀ z₀ h₁ h₂ he
    obtain ⟨m'', hm'', e1, e2⟩ := hA (x, z₀) h₁ (x₀, z) h₂ (by rw [hin, hout]; exact he)
    simp only [hin] at e1; simp only [hout] at e2
    have : m'' = (x, z) := Prod.ext e1 e2
    rw [this] at hm''; exact hm''
  have e₀₀ := fwd 0 0 (Or.inl ⟨rfl, Or.inl rfl⟩)
  have e₁₀ := fwd 1 0 (Or.inl ⟨rfl, Or.inr rfl⟩)
  have e₁₁ := fwd 1 1 (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))
  have h01 := bwd 0 1 1 0 (Or.inl ⟨rfl, Or.inl rfl⟩) (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))
    (e₀₀.trans (e₁₀.symm.trans e₁₁))
  rcases h01 with ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
  · exact absurd h (by decide)
  · rcases h with h | h
    · exact absurd h (by decide)
    · exact h (Or.inl rfl)
  · exact absurd h (by decide)

/-! ## 7. Redescription before or after assembly (a separate small instance) -/

/-- Inside parts `(landing, does R leak)`, outside records; assembly by agreement of landing. -/
def ins₀ : Set (ℕ × Bool) := {(0, true), (1, false)}
def outs₀ : Set ℕ := {1}
abbrev K₀ (x : ℕ × Bool) (y : ℕ) : Prop := y = x.1
/-- Redescription: forget which portion of `R` (keep "in `R`" and the coarse leak bit). -/
def fIn (x : ℕ × Bool) : Bool × Bool := (decide (x.1 ≠ 3), x.2)
def gOut (y : ℕ) : Bool := decide (y ≠ 3)
abbrev K₀' (x : Bool × Bool) (y : Bool) : Prop := y = x.1

theorem K₀_image : ∀ x y, K₀ x y → K₀' (fIn x) (gOut y) := by
  rintro x y rfl; rfl

/-- **Assembling first keeps "R does not leak" determined; redescribing first loses it.** -/
theorem order_fails :
    (∀ p ∈ assembleThen fIn gOut ins₀ outs₀ K₀, p.1.2 = false) ∧
      ((true, true), true) ∈ thenAssemble fIn gOut ins₀ outs₀ K₀' ∧
      ((true, false), true) ∈ thenAssemble fIn gOut ins₀ outs₀ K₀' := by
  refine ⟨?_, ⟨⟨(0, true), Or.inl rfl, rfl⟩, ⟨1, rfl, rfl⟩, rfl⟩,
    ⟨⟨(1, false), Or.inr rfl, rfl⟩, ⟨1, rfl, rfl⟩, rfl⟩⟩
  rintro _ ⟨⟨x, y⟩, ⟨hx, hy, hk⟩, rfl⟩
  have hy' : y = 1 := hy
  subst hy'
  rcases hx with rfl | rfl
  · exact absurd hk (by decide)
  · rfl

/-- The interface back condition (`Cascade.Assembly.order_exact_iff`) fails here. -/
theorem order_back_fails :
    ¬ (thenAssemble fIn gOut ins₀ outs₀ K₀' ⊆ assembleThen fIn gOut ins₀ outs₀ K₀) := by
  intro h
  obtain ⟨x', hx', y', hy', e₁, -, hk⟩ :=
    (order_exact_iff.1 h) (0, true) (Or.inl rfl) 1 rfl rfl
  have hy'' : y' = 1 := hy'
  subst hy''
  rcases hx' with rfl | rfl
  · exact absurd hk (by decide)
  · exact absurd e₁ (by decide)

end Organization.Integrated
