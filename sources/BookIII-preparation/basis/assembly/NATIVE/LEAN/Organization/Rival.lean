import Organization.Integrated
import Form.Ops.Alternatives
import Form.Check

/-!
# Organization.Rival — the integrated case as a presentation with alternatives: bridge and separation

The strongest rival representation of the inference of `Organization.Integrated` that uses only
partial presentations (`Form.Pres`) and listed alternatives, without perspectives, laws or
occurrences.

## The rival presentation

`PB` is an actual `Form.Pres`: `1 = q` (point), `2 = R` (closed whole), `3 = p₁`, `4 = p₂`,
`5 = u` (open parts; `u` unsettled, standing for the open interior).  Known: some leaf of `q`
connects to some leaf of `R`.  Excluded: `q — p₁`, `q — u`.  `askAlts` answers the landing
question `determined true` (`rival_determined`); the one-presentation route declines
(`rival_ask_declines`); deletions (`rival_drop_persp`, `rival_drop_cross` — a refusal,
`rival_drop_known`); "`R` is a closed whole" is a further rival premise (`rival_open_R`); the cross
exclusion is semantically necessary (`rival_cross_needed`).

## What translates, and what cannot

* **A premise translation over the non-idle premise lattice** (`τ`).  A premise set `T` of the
  integrated case (licensing and `CompatS` always present; any subset of `OutEv`, `Persp`,
  `Interior`, `CrossLaw`) is translated into a variant `PBv` of `PB` that excludes `q — p₁` exactly
  when `OutEv ∧ Persp ∈ T` and `q — u` exactly when `OutEv ∧ Interior ∧ CrossLaw ∈ T`.
  **For every one of the sixteen premise sets, the landing field of the integrated family equals
  the landing field of the translated presentation's completion family** (`bridge_landing`):
  both contain "lands on `p₂`", and "does not land on `p₂`" is possible on one side iff on the
  other (iff `T` is not the full set).  This agreement is **by construction**: the translated
  presentation declares the exclusions the premise set derives.  It is a theorem about the
  completion **semantics**
  (`Form.Pres.Completes`), not about `askAlts`; on one variant `askAlts` refuses while the
  semantics is open (`refusal_not_open`).
* **The translation is of premise *sets*, not of premises** (`no_additive_translation`): no
  assignment of exclusions to single premises, combined by union, reproduces the landing fields.
  Each exclusion is the image of a *conjunction* (a derivation), so the rival's declarations state
  derived rejected landings, not translated premises.
* **A sound, identity-preserving translation of situations** (`J`, `J_completes`, `J_land`): every
  situation of every premise set is sent to a completion of the translated presentation in which
  `q`'s connection reaches exactly the image of the landing; anonymous portions go to distinct leaves
  of the open holder `u`, so distinct anonymous landings stay distinct (`leafOf_injective`).
  Perspective memberships have **no image** (`J_forgets_perspectives`): `Form.Pres` has no
  vocabulary of unary classifications.
* **Separation — occurrence identity is not expressible in `Form.Pres`**
  (`completes_addEdge`, `multiple_landings`): every completion family of a presentation is closed
  under adding a licensed connection between existing leaves, so no presentation can say "exactly
  one connection from `q`".  On the translated presentation with the cross law deleted there is a
  completion in which `q` reaches both `p₂` and `u`, while in the integrated family the occurrence
  never lands on two portions (`single_landing`), and no translated situation reaches both
  (`J_not_complete`).  Completeness of `J` up to an equivalence
  therefore holds only for the landing question, not for the family: the separation is the exact
  unsupported constructor (an at-most-one constraint on connections), together with the missing
  attribute vocabulary.
-/

namespace Organization.Rival
open Form Form.Pres Organization.Integrated Cascade.Answer Cascade.Family

/-! ## The rival presentation -/

def PB : Pres := ⟨[1, 2, 3, 4, 5], [(3, 2), (4, 2), (5, 2)], [3, 4, 5], [], [5], [(1, 2)], [],
  [(1, 3), (1, 5)]⟩

theorem rival_determined : PB.askAlts 4 50 [1] [4] 1 = .determined true := by decide

theorem rival_ask_declines : (PB.ask [1] [4] 1).unsup = true := by decide

theorem rival_drop_persp :
    ({ PB with excluded := [(1, 5)] } : Pres).askAlts 4 50 [1] [4] 1 = .underdetermined := by
  decide

theorem rival_drop_cross :
    (({ PB with excluded := [(1, 3)] } : Pres).askAlts 4 50 [1] [4] 1).unsup = true := by
  decide

theorem rival_drop_known :
    ({ PB with known := [] } : Pres).askAlts 4 50 [1] [4] 1 = .underdetermined := by decide

theorem rival_open_R :
    ({ PB with openI := [2, 3, 4, 5] } : Pres).askAlts 4 50 [1] [4] 1 = .underdetermined := by
  decide

/-! ## Variants of the rival, indexed by its two exclusions -/

/-- `PB` with the exclusion `q — p₁` iff `b13` and `q — u` iff `b15`. -/
def PBv (b13 b15 : Bool) : Pres :=
  { PB with excluded := (if b13 then [(1, 3)] else []) ++ (if b15 then [(1, 5)] else []) }

theorem PBv_tt : PBv true true = PB := rfl

/-- A completion in which `q`'s one connection reaches the leaf `a`, owned by `oa`. -/
def Gl (a oa : Nat) : Comp :=
  ⟨[1, 10, 11, a], fun x => if x = 1 then some 1 else if x = 10 then some 3 else if x = 11 then some 4
    else if x = a then some oa else none, [(1, a)]⟩

/-- The leaf that receives a landing: `p₁ ↦ 10`, `p₂ ↦ 11`, an anonymous portion `n ↦ 100 + n`. -/
def leafOf (n : Nat) : Nat := if n = 0 then 10 else if n = 1 then 11 else 100 + n

/-- The referent owning that leaf: `p₁ ↦ 3`, `p₂ ↦ 4`, anonymous ↦ `u = 5`. -/
def refOf (n : Nat) : Nat := if n = 0 then 3 else if n = 1 then 4 else 5

theorem leafOf_injective : ∀ m n, m ≠ 3 → n ≠ 3 → leafOf m = leafOf n → m = n := by
  intro m n _ _ h
  unfold leafOf at h
  by_cases hm0 : m = 0 <;> by_cases hm1 : m = 1 <;> by_cases hn0 : n = 0 <;> by_cases hn1 : n = 1 <;>
    simp_all <;> omega

/-- Structural facts about every variant, checked on the declarations. -/
theorem PBv_facts (b13 b15 : Bool) :
    (PBv b13 b15).isHolder 1 = true ∧ (PBv b13 b15).isPoint 1 = true ∧
    (PBv b13 b15).isHolder 3 = true ∧ (PBv b13 b15).isPoint 3 = false ∧
    (PBv b13 b15).isHolder 4 = true ∧ (PBv b13 b15).isPoint 4 = false ∧
    (PBv b13 b15).isHolder 5 = true ∧ (PBv b13 b15).isPoint 5 = false ∧
    (PBv b13 b15).lic (some 1) (some 4) = true ∧
    (PBv b13 b15).lic (some 1) (some 3) = !b13 ∧ (PBv b13 b15).lic (some 1) (some 5) = !b15 := by
  cases b13 <;> cases b15 <;> decide

/-- **Every such one-connection structure is a completion** of the variant, if its connection is
licensed. -/
theorem Gl_completes (b13 b15 : Bool) {a oa : Nat}
    (ha : (a = 10 ∧ oa = 3) ∨ (a = 11 ∧ oa = 4) ∨ (100 ≤ a ∧ oa = 5))
    (hl : (PBv b13 b15).lic (some 1) (some oa) = true) : (PBv b13 b15).Completes (Gl a oa) := by
  obtain ⟨h1h, h1p, h3h, h3p, h4h, h4p, h5h, h5p, -, -, -⟩ := PBv_facts b13 b15
  have hown_a : (Gl a oa).owner a = some oa := by
    rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h, rfl⟩
    · simp [Gl]
    · simp [Gl]
    · simp only [Gl]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp
  have hdena : ∀ x, x ∈ (PBv b13 b15).ups oa → (PBv b13 b15).den (Gl a oa) x a :=
    fun x hx => ⟨oa, hown_a, hx⟩
  have hups2 : 2 ∈ (PBv b13 b15).ups oa := by
    rcases ha with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> cases b13 <;> cases b15 <;> decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e he; simp [Gl] at he; subst he; simp [Gl]
  · intro x hx o ho
    simp only [Gl, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · simp [Gl] at ho; subst ho; exact ⟨h1h, fun _ => rfl⟩
    · simp [Gl] at ho; subst ho; exact ⟨h3h, fun h => by rw [h3p] at h; cases h⟩
    · simp [Gl] at ho; subst ho; exact ⟨h4h, fun h => by rw [h4p] at h; cases h⟩
    · rw [hown_a] at ho; cases ho
      rcases ha with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact ⟨h3h, fun h => by rw [h3p] at h; cases h⟩
      · exact ⟨h4h, fun h => by rw [h4p] at h; cases h⟩
      · exact ⟨h5h, fun h => by rw [h5p] at h; cases h⟩
  · intro x hx hu
    have hx' : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
      simp only [PBv, PB, List.mem_cons, List.not_mem_nil, or_false] at hx hu; omega
    rcases hx' with rfl | rfl | rfl | rfl
    · exact ⟨1, by simp [Gl], 1, by simp [Gl], by cases b13 <;> cases b15 <;> decide⟩
    · exact ⟨10, by simp [Gl], 3, by simp [Gl], by cases b13 <;> cases b15 <;> decide⟩
    · exact ⟨10, by simp [Gl], 3, by simp [Gl], by cases b13 <;> cases b15 <;> decide⟩
    · exact ⟨11, by simp [Gl], 4, by simp [Gl], by cases b13 <;> cases b15 <;> decide⟩
  · intro e he; simp [Gl] at he; subst he
    show (PBv b13 b15).lic ((Gl a oa).owner 1) ((Gl a oa).owner a) = true
    rw [hown_a]; simpa [Gl] using hl
  · intro e he
    have : e = (1, 2) := by simpa [PBv, PB] using he
    subst this
    exact ⟨(1, a), by simp [Gl], ⟨1, by simp [Gl], by cases b13 <;> cases b15 <;> decide⟩,
      hdena 2 hups2⟩

/-- In a one-connection structure, the landing question asks whether the connection reaches `p₂`. -/
theorem Gl_ans (b13 b15 : Bool) {a oa : Nat}
    (ha : (a = 10 ∧ oa = 3) ∨ (a = 11 ∧ oa = 4) ∨ (100 ≤ a ∧ oa = 5))
    (hl : (PBv b13 b15).lic (some 1) (some oa) = true) :
    (PBv b13 b15).Ans (Gl a oa) [1] [4] 1 ↔ oa = 4 := by
  have hG := Gl_completes b13 b15 ha hl
  have hown_a : (Gl a oa).owner a = some oa := by
    rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h, rfl⟩
    · simp [Gl]
    · simp [Gl]
    · simp only [Gl]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp
  constructor
  · rintro ⟨x, c, k, -, ⟨y, hy, o, ho, hyo⟩, h1, h2, w⟩
    have hk : k = 1 := by omega
    subst hk
    have hy' : y = 4 := by simpa using hy
    subst hy'
    cases w with
    | cons he w' =>
      cases w'
      have he' : (x, c) = (1, a) := by simpa [Gl] using he
      simp only [Prod.mk.injEq] at he'
      obtain ⟨-, rfl⟩ := he'
      rw [hown_a] at ho; cases ho
      rcases ha with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact absurd hyo (by cases b13 <;> cases b15 <;> decide)
      · rfl
      · exact absurd hyo (by cases b13 <;> cases b15 <;> decide)
  · intro h4
    subst h4
    exact ⟨1, a, 1, ⟨1, by simp, 1, by simp [Gl], by cases b13 <;> cases b15 <;> decide⟩,
      ⟨4, by simp, 4, hown_a, by cases b13 <;> cases b15 <;> decide⟩, le_rfl, le_rfl,
      .cons (by simp [Gl]) (.nil _)⟩

/-- **The variant with both exclusions determines the landing semantically**: every completion has
a connection from `q` to a leaf of `p₂`.  (The known connection must land below `R`; the two
exclusions and the closed whole `R` leave only `p₂`.) -/
theorem PB_determined (G : Comp) (hG : PB.Completes G) : PB.Ans G [1] [4] 1 := by
  obtain ⟨f, hf, ⟨o, ho, h1⟩, ⟨o', ho', h2⟩⟩ := hG.kn (1, 2) (by decide)
  have hl := hG.edges f hf
  have hoR := PB.mem_refs_of_isHolder (hG.own f.1 hl.1 o ho).1
  have ho'H := (hG.own f.2 hl.2 o' ho').1
  have ho'R := PB.mem_refs_of_isHolder ho'H
  have hq : o = 1 := by
    have key : ∀ o ∈ PB.refs, 1 ∈ PB.ups o → o = 1 := by decide
    exact key o hoR h1
  subst hq
  have hlic := hG.lic f hf
  rw [ho, ho'] at hlic
  have h4 : o' = 4 := by
    have key : ∀ o' ∈ PB.refs, 2 ∈ PB.ups o' → PB.isHolder o' = true →
        PB.lic (some 1) (some o') = true → o' = 4 := by decide
    exact key o' ho'R h2 ho'H hlic
  subst h4
  exact ⟨f.1, f.2, 1, ⟨1, by simp, 1, ho, by decide⟩, ⟨4, by simp, 4, ho', by decide⟩, le_rfl, le_rfl,
    .cons (by simpa using hf) (.nil _)⟩

/-! ## The premise lattice and its translation -/

/-- A premise set: licensing and `CompatS` always; the four flags select `OutEv`, `Persp`,
`Interior`, `CrossLaw`.  (`CompatR` is idle, `compatR_redundant`, and is left out.) -/
structure Prem where
  outEv : Bool
  persp : Bool
  interior : Bool
  cross : Bool
  deriving DecidableEq, Repr

/-- The integrated family under a premise set. -/
def ΓT (T : Prem) : Set Sit :=
  {s | Lic s ∧ CompatS s ∧ (T.outEv = true → OutEv s) ∧ (T.persp = true → Persp s) ∧
    (T.interior = true → Interior s) ∧ (T.cross = true → CrossLaw s)}

def full : Prem := ⟨true, true, true, true⟩

/-- **The translation of premise sets into rival declarations.** -/
def τ (T : Prem) : Pres := PBv (T.outEv && T.persp) (T.outEv && T.interior && T.cross)

theorem τ_full : τ full = PB := rfl

theorem base_mem_ΓT (T : Prem) : Integrated.base ∈ ΓT T :=
  ⟨by decide, rfl, fun _ => rfl, fun _ => rfl, fun _ => interior_std,
    fun _ => cross_std _ (by decide) (by decide)⟩

/-- On the integrated side, "does not land on `p₂`" is possible exactly off the full set. -/
theorem gamma_open_iff (T : Prem) : (∃ s ∈ ΓT T, s.land ≠ 1) ↔ T ≠ full := by
  constructor
  · rintro ⟨s, ⟨hl, hc, ho, hp, hi, hx⟩, hne⟩ hT
    subst hT
    exact hne (land_eq_of hl (hp rfl) (hi rfl) (hx rfl) (hc ▸ ho rfl))
  · intro hT
    obtain ⟨o, p, i, c⟩ := T
    by_cases ho : o = true
    · by_cases hp : p = true
      · by_cases hi : i = true
        · by_cases hc : c = true
          · subst ho hp hi hc; exact absurd rfl hT
          · -- cross deleted: an anonymous portion in `S` receives the landing
            refine ⟨mk 2 2 true (sOf [1, 2, 3]) stdCls, ⟨by decide, rfl, fun _ => rfl, fun _ => rfl,
              fun _ => interior_std, fun h => absurd h hc⟩, by decide⟩
        · refine ⟨mk 2 2 true (sOf [1, 2, 3]) (bodyAt 2), ⟨by decide, rfl, fun _ => rfl, fun _ => rfl,
            fun h => absurd h hi, fun _ => cross_bodyAt 2 (by decide) _ (by decide) (by decide)⟩, by decide⟩
      · refine ⟨mk 0 0 true (sOf [0, 1, 3]) stdCls, ⟨by decide, rfl, fun _ => rfl, fun h => absurd h hp,
          fun _ => interior_std, fun _ => cross_std _ (by decide) (by decide)⟩, by decide⟩
    · refine ⟨mk 0 0 false (sOf [1, 3]) stdCls, ⟨by decide, rfl, fun h => absurd h ho, fun _ => rfl,
        fun _ => interior_std, fun _ => cross_std _ (by decide) (by decide)⟩, by decide⟩

/-- On the rival side, "does not reach `p₂`" is possible exactly when an exclusion is missing. -/
theorem rival_open_iff (b13 b15 : Bool) :
    (∃ G, (PBv b13 b15).Completes G ∧ ¬ (PBv b13 b15).Ans G [1] [4] 1) ↔ ¬ (b13 = true ∧ b15 = true) := by
  constructor
  · rintro ⟨G, hG, hn⟩ ⟨rfl, rfl⟩
    exact hn (PB_determined G hG)
  · intro h
    by_cases h13 : b13 = true
    · have h15 : b15 = false := by cases b15 <;> simp_all
      subst h13 h15
      refine ⟨Gl 105 5, Gl_completes true false (Or.inr (Or.inr ⟨by omega, rfl⟩)) (by decide), ?_⟩
      rw [Gl_ans true false (Or.inr (Or.inr ⟨by omega, rfl⟩)) (by decide)]; decide
    · have h13' : b13 = false := by cases b13 <;> simp_all
      subst h13'
      have hl : (PBv false b15).lic (some 1) (some 3) = true := by cases b15 <;> decide
      refine ⟨Gl 10 3, Gl_completes false b15 (Or.inl ⟨rfl, rfl⟩) hl, ?_⟩
      rw [Gl_ans false b15 (Or.inl ⟨rfl, rfl⟩) hl]; decide

/-- The rival side always admits a completion reaching `p₂`. -/
theorem rival_yes (b13 b15 : Bool) :
    ∃ G, (PBv b13 b15).Completes G ∧ (PBv b13 b15).Ans G [1] [4] 1 := by
  have hl : (PBv b13 b15).lic (some 1) (some 4) = true := (PBv_facts b13 b15).2.2.2.2.2.2.2.2.1
  exact ⟨Gl 11 4, Gl_completes b13 b15 (Or.inr (Or.inl ⟨rfl, rfl⟩)) hl,
    (Gl_ans b13 b15 (Or.inr (Or.inl ⟨rfl, rfl⟩)) hl).2 rfl⟩

/-- **The bridge**: for every premise set, the landing field of the integrated family and the
landing field of the translated presentation's completions agree — both contain "lands on `p₂`",
and the negative answer is possible on one side iff on the other. -/
theorem bridge_landing (T : Prem) :
    ((∃ s ∈ ΓT T, s.land = 1) ∧ ∃ G, (τ T).Completes G ∧ (τ T).Ans G [1] [4] 1) ∧
      ((∃ s ∈ ΓT T, s.land ≠ 1) ↔ ∃ G, (τ T).Completes G ∧ ¬ (τ T).Ans G [1] [4] 1) := by
  refine ⟨⟨⟨Integrated.base, base_mem_ΓT T, rfl⟩, rival_yes _ _⟩, ?_⟩
  rw [gamma_open_iff]; simp only [τ]; rw [rival_open_iff]
  obtain ⟨o, p, i, c⟩ := T
  cases o <;> cases p <;> cases i <;> cases c <;> decide

/-- On the variant with the cross exclusion deleted, Book I's alternatives route **refuses**
while the completion semantics is **open**: a refusal is not an open answer. -/
theorem refusal_not_open :
    ((τ ⟨true, true, true, false⟩).askAlts 4 50 [1] [4] 1).unsup = true ∧
      (∃ G, (τ ⟨true, true, true, false⟩).Completes G ∧ (τ ⟨true, true, true, false⟩).Ans G [1] [4] 1) ∧
      (∃ G, (τ ⟨true, true, true, false⟩).Completes G ∧ ¬ (τ ⟨true, true, true, false⟩).Ans G [1] [4] 1) :=
  ⟨by decide, rival_yes _ _, (rival_open_iff true false).2 (by decide)⟩

/-- The flag of premise `k` (`0 = OutEv`, `1 = Persp`, `2 = Interior`, `3 = CrossLaw`). -/
def flag (T : Prem) (k : Fin 4) : Bool :=
  if k = 0 then T.outEv else if k = 1 then T.persp else if k = 2 then T.interior else T.cross

/-- The premise set containing exactly the premises `k` and `k'`. -/
def pair (k k' : Fin 4) : Prem :=
  ⟨decide (k = 0 ∨ k' = 0), decide (k = 1 ∨ k' = 1), decide (k = 2 ∨ k' = 2), decide (k = 3 ∨ k' = 3)⟩

theorem flag_pair_left (k k' : Fin 4) : flag (pair k k') k = true := by
  revert k k'; decide
theorem flag_pair_right (k k' : Fin 4) : flag (pair k k') k' = true := by
  revert k k'; decide
theorem pair_ne_full (k k' : Fin 4) : pair k k' ≠ full := by
  revert k k'; decide

/-- **No premise-wise translation**: no assignment of the two exclusions to single premises,
combined by union (an exclusion is declared iff some present premise is assigned it), makes the
translated presentation determined exactly when the integrated family is — which `bridge_landing`
requires.  Scope: translations into the exclusions `q — p₁`, `q — u` over the skeleton of `PB`. -/
theorem no_additive_translation :
    ¬ ∃ t13 t15 : Fin 4 → Bool, ∀ T : Prem,
      ((∃ k, flag T k = true ∧ t13 k = true) ∧ (∃ k, flag T k = true ∧ t15 k = true)) ↔ T = full := by
  rintro ⟨t13, t15, h⟩
  obtain ⟨⟨k, -, hk⟩, ⟨k', -, hk'⟩⟩ := (h full).2 rfl
  exact pair_ne_full k k' ((h (pair k k')).1
    ⟨⟨k, flag_pair_left k k', hk⟩, ⟨k', flag_pair_right k k', hk'⟩⟩)

/-! ## The translation of situations -/

/-- **The translation of a situation**: `q`'s one connection reaches the leaf of the landing. -/
def J (s : Sit) : Comp := Gl (leafOf s.land) (refOf s.land)

theorem leaf_ref (n : Nat) :
    (leafOf n = 10 ∧ refOf n = 3) ∨ (leafOf n = 11 ∧ refOf n = 4) ∨ (100 ≤ leafOf n ∧ refOf n = 5) := by
  unfold leafOf refOf
  by_cases h0 : n = 0
  · simp [h0]
  · by_cases h1 : n = 1
    · simp [h1]
    · simp only [if_neg h0, if_neg h1]; right; right; exact ⟨by omega, by first | rfl | trivial⟩

/-- The translated landing is licensed in the translated presentation. -/
theorem J_lic (T : Prem) {s : Sit} (hs : s ∈ ΓT T) : (τ T).lic (some 1) (some (refOf s.land)) = true := by
  obtain ⟨hl, hc, ho, hp, hi, hx⟩ := hs
  have f := PBv_facts (T.outEv && T.persp) (T.outEv && T.interior && T.cross)
  unfold τ
  by_cases h0 : s.land = 0
  · rw [show refOf s.land = 3 by simp [refOf, h0], f.2.2.2.2.2.2.2.2.2.1]
    -- the landing on `p₁` is admitted only if `OutEv ∧ Persp` is not in `T`
    cases hoe : T.outEv <;> cases hpe : T.persp <;> simp
    have : s.inS s.land = true := hc ▸ ho hoe
    rw [h0, hp hpe] at this; cases this
  · by_cases h1 : s.land = 1
    · rw [show refOf s.land = 4 by simp [refOf, h1]]; exact f.2.2.2.2.2.2.2.2.1
    · rw [show refOf s.land = 5 by simp [refOf, h0, h1], f.2.2.2.2.2.2.2.2.2.2]
      cases hoe : T.outEv <;> cases hie : T.interior <;> cases hce : T.cross <;> simp
      have hS : s.inS s.land = true := hc ▸ ho hoe
      have hn : ¬ Named s.land := by
        rintro (h | h | h)
        · exact h0 h
        · exact h1 h
        · exact hl h
      have hcl := hx hce s.land
      rw [hi hie _ hn] at hcl
      simp only [Cross] at hcl
      rw [hcl] at hS; cases hS

/-- **Soundness of the translation**: every situation of every premise set goes to a completion of
the translated presentation. -/
theorem J_completes (T : Prem) {s : Sit} (hs : s ∈ ΓT T) : (τ T).Completes (J s) :=
  Gl_completes _ _ (leaf_ref s.land) (J_lic T hs)

/-- **The translation preserves the landing question.** -/
theorem J_land (T : Prem) {s : Sit} (hs : s ∈ ΓT T) : (τ T).Ans (J s) [1] [4] 1 ↔ s.land = 1 := by
  unfold J τ
  rw [Gl_ans _ _ (leaf_ref s.land) (J_lic T hs)]
  unfold refOf
  by_cases h0 : s.land = 0
  · simp [h0]
  · by_cases h1 : s.land = 1
    · simp [h1]
    · simp [h0, h1]

/-- **Perspective memberships have no image**: situations differing only in their perspectives
translate to the same completion. -/
theorem J_forgets_perspectives (s s' : Sit) (h : s.land = s'.land) : J s = J s' := by
  unfold J; rw [h]

/-! ## The separation: occurrence identity -/

/-- **Completion families are closed under adding a licensed connection** between existing leaves. -/
theorem completes_addEdge {P : Pres} {G : Comp} (hG : P.Completes G) {e : Edge}
    (h1 : e.1 ∈ G.leaves) (h2 : e.2 ∈ G.leaves) (hl : P.lic (G.owner e.1) (G.owner e.2) = true) :
    P.Completes ⟨G.leaves, G.owner, e :: G.E⟩ where
  edges f hf := by
    rcases List.mem_cons.1 hf with rfl | hf
    · exact ⟨h1, h2⟩
    · exact hG.edges f hf
  own := hG.own
  pres := hG.pres
  lic f hf := by
    rcases List.mem_cons.1 hf with rfl | hf
    · exact hl
    · exact hG.lic f hf
  kn f hf := by
    obtain ⟨g, hg, hd⟩ := hG.kn f hf
    exact ⟨g, List.mem_cons_of_mem _ hg, hd⟩

/-- In the integrated family the occurrence never lands on two portions: it has one landing. -/
theorem single_landing (T : Prem) : ∀ s ∈ ΓT T, ∀ m n, s.land = m → s.land = n → m = n := by
  intro s _ m n h1 h2; rw [← h1, ← h2]

/-- **The rival cannot say "one connection"**: with the cross law deleted, the translated
presentation has a completion in which `q` reaches both `p₂` and the anonymous interior. -/
theorem multiple_landings :
    let P := τ ⟨true, true, true, false⟩
    ∃ G, P.Completes G ∧ P.Ans G [1] [4] 1 ∧ P.Ans G [1] [5] 1 := by
  intro P
  have hG : P.Completes (Gl 105 5) :=
    Gl_completes true false (Or.inr (Or.inr ⟨by omega, rfl⟩)) (by decide)
  have hG2 : P.Completes ⟨(Gl 105 5).leaves, (Gl 105 5).owner, (1, 11) :: (Gl 105 5).E⟩ :=
    completes_addEdge hG (by simp [Gl]) (by simp [Gl]) (by decide)
  refine ⟨_, hG2, (P.ansB_iff hG2 [1] [4] 1).1 (by decide), (P.ansB_iff hG2 [1] [5] 1).1 (by decide)⟩

/-- In a one-connection structure, a route from `q` to `y` reaches a referent above the leaf's
owner. -/
theorem Gl_reach (b13 b15 : Bool) {a oa y : Nat}
    (ha : (a = 10 ∧ oa = 3) ∨ (a = 11 ∧ oa = 4) ∨ (100 ≤ a ∧ oa = 5))
    (h : (PBv b13 b15).Ans (Gl a oa) [1] [y] 1) : y ∈ (PBv b13 b15).ups oa := by
  have hown_a : (Gl a oa).owner a = some oa := by
    rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h, rfl⟩
    · simp [Gl]
    · simp [Gl]
    · simp only [Gl]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; simp
  obtain ⟨x, c, k, -, ⟨y', hy, o, ho, hyo⟩, h1, h2, w⟩ := h
  have hk : k = 1 := by omega
  subst hk
  have hy' : y' = y := by simpa using hy
  subst hy'
  cases w with
  | cons he w' =>
    cases w'
    have he' : (x, c) = (1, a) := by simpa [Gl] using he
    simp only [Prod.mk.injEq] at he'
    obtain ⟨-, rfl⟩ := he'
    rw [hown_a] at ho; cases ho; exact hyo

/-- **The translation is not complete up to the reach profile**: the completion of
`multiple_landings` reaches both `p₂` and `u`, and no translated situation does. -/
theorem J_not_complete :
    let T : Prem := ⟨true, true, true, false⟩
    ∀ s ∈ ΓT T, ¬ ((τ T).Ans (J s) [1] [4] 1 ∧ (τ T).Ans (J s) [1] [5] 1) := by
  intro T s hs ⟨h4, h5⟩
  have r4 := Gl_reach _ _ (leaf_ref s.land) h4
  have r5 := Gl_reach _ _ (leaf_ref s.land) h5
  rcases leaf_ref s.land with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] at r4 r5 <;>
    revert r4 r5 <;> decide

end Organization.Rival
