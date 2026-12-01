import Cascade.Supply
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Cascade.Support — what an answer rests on: supports, essential and relevant premises

A **premise catalogue** is a set of premises `P`, each read as a condition `prem p` on situations, over a
background family `base`.  A set `S` of premises admits the family `fam base prem S`; more premises admit
fewer situations (`fam_anti`), so every answer field is antitone in the premises (`field_anti`).

**Exclusion is the common form.**  `S` **excludes** a set `X` of answers when no situation it admits
answers in `X` (`Excludes`; `excludes_iff_field`).  The three verdicts are exclusions:
*no admissible situation* is the exclusion of every answer (`excludes_univ_iff`); *determined `a`* is the
exclusion of every other answer together with a member (`determined_iff_excludes`); a *possible* answer is
witnessed by a member, never by premises.  Exclusion is upward closed in the premises
(`Excludes.mono`), so it is described by its minimal premise sets:

* a **support** of an exclusion within a catalogue `C` is a subset of `C` that excludes and no proper
  subset of which does (`IsSupport`); equivalently, removing any one of its members loses the exclusion
  (`isSupport_iff_single`); in a finite catalogue every excluding subset contains a support
  (`exists_support`);
* a premise is **essential** when removing it alone from the catalogue loses the exclusion (`Essential`):
  this is single-premise ablation, and in a finite catalogue it holds exactly for the premises that lie
  in **every** support (`essential_iff_forall_support`);
* a premise is **relevant** when it lies in **some** support (`Relevant`); in a finite catalogue that
  excludes, removing all irrelevant premises at once keeps the exclusion (`excludes_relevant`).

**What does not hold.**  Supports need not be unique and an inessential premise need not be dispensable:
with two alternative supports, neither premise is essential, yet removing both loses the exclusion
(`Alternatives.alternatives`); with a synergistic support, neither premise excludes alone and both are
essential (`Synergy.synergy`).  So "removing a member of a support changes the verdict" holds of the
support (`IsSupport.remove_member`), not of the catalogue (`Alternatives.member_removal_keeps`); and
"removing anything outside a support changes nothing" holds for any set of removals that keeps the
support (`Excludes.mono`).  **A support must not prove a determination through emptiness**: conflicting
premises exclude every answer (`conflict_excludes_everything`); a support of a determination explains
it only together with a member of the full family, which every subfamily inherits
(`determined_of_support`).

**Recorded versus added supply.**  If the premises split into recorded and added ones, an exclusion holds
under the recorded premises alone iff some support lies inside them (`recorded_iff_support`, finite
catalogues): when the full catalogue excludes `X`, the exclusion *rests on added supply* exactly when
every support meets the added premises.  (For a determination, add a member of the recorded family:
conflicting recorded premises exclude every answer.)

**Finiteness is needed**: over an infinite catalogue an exclusion may have no support, so that no premise
is essential although each lies in every support, and the relevant premises do not exclude
(`Infinite.no_support`, `Infinite.none_essential`, `Infinite.relevant_fails`).

**Executable** (§5).  The deletion filter `shrink` walks a premise list once, dropping each premise whose
removal keeps a monotone test true; it returns a sublist on which the test holds and from which no
premise can be dropped (`shrink_sound`, `shrink_minimal`), using one test per premise (`shrinkC_snd`).  For a
listed background with Boolean premises, `excludesB` decides exclusion exactly (`excludesB_iff`), so
`shrink` computes a support (`shrink_isSupport`); `Cascade.Language.Listed.explain` computes the same for
listed questions of the general language, with the constraints as premises.
-/

namespace Cascade.Support
open Cascade.Answer Cascade.Family

section Sets
variable {M A P : Type} (base : Set M) (prem : P → M → Prop) (q : M → A)

/-- The family admitted by a set of premises. -/
def fam (S : Set P) : Set M := {m | m ∈ base ∧ ∀ p ∈ S, prem p m}

variable {base prem q}

theorem fam_anti {S T : Set P} (h : S ⊆ T) : fam base prem T ⊆ fam base prem S :=
  fun _ hm => ⟨hm.1, fun p hp => hm.2 p (h hp)⟩

/-- **Every answer field is antitone in the premises.** -/
theorem field_anti {S T : Set P} (h : S ⊆ T) : Field (fam base prem T) q ⊆ Field (fam base prem S) q :=
  Set.image_mono (fam_anti h)

theorem fam_empty_premises : fam base prem (∅ : Set P) = base := by
  ext m; simp [fam]

/-- On a premise record (`Cascade.Supply.famOf`), the family of the record's premises. -/
theorem famOf_eq_fam (ps : List (M → Prop)) :
    Cascade.Supply.famOf base ps = fam base (fun p : M → Prop => p) {p | p ∈ ps} := rfl

variable (base prem q)

/-- `S` **excludes** the answers `X`: no situation it admits answers in `X`. -/
def Excludes (X : Set A) (S : Set P) : Prop := ∀ m ∈ fam base prem S, q m ∉ X

variable {base prem q}
variable {X : Set A} {S T C : Set P}

theorem excludes_iff_field : Excludes base prem q X S ↔ Disjoint (Field (fam base prem S) q) X := by
  rw [Set.disjoint_left]
  constructor
  · rintro h _ ⟨m, hm, rfl⟩; exact h m hm
  · intro h m hm; exact h ⟨m, hm, rfl⟩

/-- **Exclusion is upward closed in the premises.** -/
theorem Excludes.mono (h : Excludes base prem q X S) (hST : S ⊆ T) : Excludes base prem q X T :=
  fun m hm => h m (fam_anti hST hm)

/-- *No admissible situation* is the exclusion of every answer. -/
theorem excludes_univ_iff : Excludes base prem q Set.univ S ↔ fam base prem S = ∅ := by
  constructor
  · intro h; exact Set.eq_empty_of_forall_notMem fun m hm => h m hm trivial
  · intro h m hm; rw [h] at hm; exact absurd hm (Set.notMem_empty m)

/-- *Determined `a`* is the exclusion of every other answer, with a member. -/
theorem determined_iff_excludes {a : A} :
    Field.Determined (fam base prem S) q a ↔
      (fam base prem S).Nonempty ∧ Excludes base prem q {b | b ≠ a} S := by
  constructor
  · rintro ⟨hne, h⟩; exact ⟨hne, fun m hm hb => hb (h m hm)⟩
  · rintro ⟨hne, h⟩; exact ⟨hne, fun m hm => by_contra fun hb => h m hm hb⟩

/-- **Conflicting premises exclude everything** — and so "support" every determination. -/
theorem conflict_excludes_everything (h : fam base prem S = ∅) (X : Set A) : Excludes base prem q X S := by
  intro m hm; rw [h] at hm; exact absurd hm (Set.notMem_empty m)

/-- **A support explains a determination only with a member of the full family**, which every
subfamily inherits: then both the support's family and the full family determine `a`. -/
theorem determined_of_support {a : A} (hS : S ⊆ C) (hx : Excludes base prem q {b | b ≠ a} S)
    (hne : (fam base prem C).Nonempty) :
    Field.Determined (fam base prem S) q a ∧ Field.Determined (fam base prem C) q a :=
  ⟨determined_iff_excludes.2 ⟨hne.mono (fam_anti hS), hx⟩,
    determined_iff_excludes.2 ⟨hne, hx.mono hS⟩⟩

/-! ## Supports, essential and relevant premises -/

variable (base prem q X)

/-- A **support** of the exclusion of `X` within the catalogue `C`. -/
def IsSupport (C S : Set P) : Prop :=
  S ⊆ C ∧ Excludes base prem q X S ∧ ∀ T, T ⊂ S → ¬ Excludes base prem q X T

/-- A premise is **essential**: removing it alone from the catalogue loses the exclusion. -/
def Essential (C : Set P) (p : P) : Prop :=
  p ∈ C ∧ Excludes base prem q X C ∧ ¬ Excludes base prem q X (C \ {p})

/-- A premise is **relevant**: it lies in some support. -/
def Relevant (C : Set P) (p : P) : Prop := ∃ S, IsSupport base prem q X C S ∧ p ∈ S

variable {base prem q X}

/-- **Minimality by single deletions.**  An excluding set is a support iff no single premise can be
removed from it. -/
theorem isSupport_iff_single (hSC : S ⊆ C) (hx : Excludes base prem q X S) :
    IsSupport base prem q X C S ↔ ∀ p ∈ S, ¬ Excludes base prem q X (S \ {p}) := by
  constructor
  · intro h p hp hx'
    exact h.2.2 (S \ {p}) (Set.sdiff_singleton_ssubset.2 hp) hx'
  · intro h
    refine ⟨hSC, hx, fun T hT hxT => ?_⟩
    obtain ⟨p, hpS, hpT⟩ := Set.exists_of_ssubset hT
    exact h p hpS (hxT.mono fun r hr => ⟨hT.1 hr, fun e => hpT (e ▸ hr)⟩)

/-- Removing a member of a support from the **support** loses the exclusion. -/
theorem IsSupport.remove_member (h : IsSupport base prem q X C S) {p : P} (hp : p ∈ S) :
    ¬ Excludes base prem q X (S \ {p}) :=
  (isSupport_iff_single h.1 h.2.1).1 h p hp

/-- **In a finite catalogue every excluding subset contains a support.** -/
theorem exists_support [DecidableEq P] (T : Finset P) (hTC : (↑T : Set P) ⊆ C)
    (hx : Excludes base prem q X ↑T) : ∃ S : Finset P, S ⊆ T ∧ IsSupport base prem q X C ↑S := by
  revert hTC hx
  refine Finset.strongInductionOn T ?_
  intro T ih hTC hx
  by_cases hmin : ∀ p ∈ T, ¬ Excludes base prem q X ((↑T : Set P) \ {p})
  · exact ⟨T, subset_rfl, (isSupport_iff_single hTC hx).2 fun p hp => hmin p hp⟩
  · obtain ⟨p, hp, hx'⟩ : ∃ p ∈ T, Excludes base prem q X ((↑T : Set P) \ {p}) := by
      by_contra hc; exact hmin fun p hp h => hc ⟨p, hp, h⟩
    have e : ((↑T : Set P) \ {p}) = ↑(T.erase p) := by
      ext r; simp [and_comm]
    rw [e] at hx'
    obtain ⟨S, hS, hsup⟩ := ih (T.erase p) (Finset.erase_ssubset hp)
      (fun r hr => hTC (Finset.mem_of_mem_erase hr)) hx'
    exact ⟨S, hS.trans (Finset.erase_subset p T), hsup⟩

/-- An essential premise lies in every support. -/
theorem Essential.mem_support {p : P} (he : Essential base prem q X C p)
    {S : Set P} (hS : IsSupport base prem q X C S) : p ∈ S := by
  by_contra hp
  exact he.2.2 (hS.2.1.mono fun r hr => ⟨hS.1 hr, fun e => hp (e ▸ hr)⟩)

/-- **Essential = in every support** (finite catalogues): single-premise ablation detects exactly the
premises common to all supports. -/
theorem essential_iff_forall_support [DecidableEq P] (C : Finset P) (hx : Excludes base prem q X ↑C)
    {p : P} : Essential base prem q X ↑C p ↔ p ∈ C ∧ ∀ S, IsSupport base prem q X ↑C S → p ∈ S := by
  constructor
  · intro he; exact ⟨he.1, fun S hS => he.mem_support hS⟩
  · rintro ⟨hp, hall⟩
    refine ⟨hp, hx, fun hx' => ?_⟩
    have e : ((↑C : Set P) \ {p}) = ↑(C.erase p) := by
      ext r; simp [and_comm]
    rw [e] at hx'
    obtain ⟨S, hS, hsup⟩ := exists_support (C.erase p) (fun r hr => Finset.mem_of_mem_erase hr) hx'
    exact (Finset.notMem_erase p C) (hS (hall _ hsup))

/-- **Removing every irrelevant premise at once keeps the exclusion** (finite catalogues). -/
theorem excludes_relevant [DecidableEq P] (C : Finset P) (hx : Excludes base prem q X ↑C) :
    Excludes base prem q X {p | p ∈ C ∧ Relevant base prem q X ↑C p} := by
  obtain ⟨S, -, hS⟩ := exists_support C le_rfl hx
  exact hS.2.1.mono fun p hp => ⟨hS.1 hp, ↑S, hS, hp⟩

/-- **Recorded versus added supply** (finite catalogues).  Within a catalogue `C`, the premises `R`
alone exclude `X` iff some support of the exclusion lies inside `R`. -/
theorem recorded_iff_support [DecidableEq P] (C R : Finset P) (hR : R ⊆ C) :
    Excludes base prem q X ↑R ↔ ∃ S, IsSupport base prem q X ↑C S ∧ S ⊆ ↑R := by
  constructor
  · intro hx
    obtain ⟨S, hS, hsup⟩ := exists_support R (Finset.coe_subset.2 hR) hx
    exact ⟨↑S, hsup, Finset.coe_subset.2 hS⟩
  · rintro ⟨S, hS, hSR⟩; exact hS.2.1.mono hSR

end Sets

/-! ## Countermodels -/

/-! **Alternative supports.**  Over the situations `{0, 1, 2}`, premises `0` and `1` both say "not 2":
each alone excludes the answer *yes* to "is it 2?", neither is essential, and removing both loses the
exclusion. -/
namespace Alternatives

def prem : Fin 2 → Fin 3 → Prop := fun _ m => m ≠ 2
def q : Fin 3 → Bool := fun m => decide (m = 2)
def C : Set (Fin 2) := Set.univ
def X : Set Bool := {true}

theorem excludes_each (i : Fin 2) : Excludes Set.univ prem q X {i} := by
  intro m hm hX
  have h := hm.2 i (Set.mem_singleton i)
  simp only [X, q, Set.mem_singleton_iff, decide_eq_true_eq] at hX
  exact h hX

theorem removing_both_loses : ¬ Excludes Set.univ prem q X (∅ : Set (Fin 2)) := by
  intro h
  exact h 2 ⟨trivial, fun _ hp => absurd hp (Set.notMem_empty _)⟩ (by simp [X, q])

theorem not_essential (i : Fin 2) : ¬ Essential Set.univ prem q X C i := by
  rintro ⟨-, -, h⟩
  fin_cases i
  · exact h ((excludes_each 1).mono fun j hj => by
      simp only [Set.mem_singleton_iff] at hj; subst hj; simp [C])
  · exact h ((excludes_each 0).mono fun j hj => by
      simp only [Set.mem_singleton_iff] at hj; subst hj; simp [C])

/-- Two supports, neither premise essential, and the two together needed. -/
theorem alternatives :
    IsSupport Set.univ prem q X C {0} ∧ IsSupport Set.univ prem q X C {1} ∧
      (∀ i, ¬ Essential Set.univ prem q X C i) ∧ ¬ Excludes Set.univ prem q X (C \ {0, 1}) := by
  have hsup : ∀ i : Fin 2, IsSupport Set.univ prem q X C {i} := fun i =>
    (isSupport_iff_single (Set.subset_univ _) (excludes_each i)).2 fun p hp => by
      simp only [Set.mem_singleton_iff] at hp; subst hp
      rw [show ({p} : Set (Fin 2)) \ {p} = ∅ by simp]
      exact removing_both_loses
  refine ⟨hsup 0, hsup 1, not_essential, ?_⟩
  rw [show C \ {0, 1} = ∅ by ext i; fin_cases i <;> simp [C]]
  exact removing_both_loses

/-- Removing a member of a support from the **catalogue** can keep the exclusion. -/
theorem member_removal_keeps :
    IsSupport Set.univ prem q X C {0} ∧ (0 : Fin 2) ∈ ({0} : Set (Fin 2)) ∧
      Excludes Set.univ prem q X (C \ {0}) :=
  ⟨alternatives.1, rfl, (excludes_each 1).mono fun j hj => by
    simp only [Set.mem_singleton_iff] at hj; subst hj; simp [C]⟩

end Alternatives

/-! **Synergy.**  Over `Bool × Bool`, premise `0` says the first coordinate is true and premise `1` the
second: together they determine *yes* to "are both true?"; neither excludes *no* alone; both are
essential. -/
namespace Synergy

def prem : Fin 2 → Bool × Bool → Prop
  | 0, m => m.1 = true
  | 1, m => m.2 = true
def q : Bool × Bool → Bool := fun m => m.1 && m.2
def X : Set Bool := {false}

theorem both_exclude : Excludes Set.univ prem q X Set.univ := by
  rintro ⟨a, b⟩ hm hX
  have h0 : a = true := hm.2 0 trivial
  have h1 : b = true := hm.2 1 trivial
  subst h0; subst h1
  simp [X, q] at hX

theorem alone_fails (i : Fin 2) : ¬ Excludes Set.univ prem q X {i} := by
  intro h
  fin_cases i
  · exact h (true, false) ⟨trivial, fun j hj => by
      simp only [Set.mem_singleton_iff] at hj; subst hj; rfl⟩ rfl
  · exact h (false, true) ⟨trivial, fun j hj => by
      simp only [Set.mem_singleton_iff] at hj; subst hj; rfl⟩ rfl

theorem synergy :
    IsSupport Set.univ prem q X Set.univ Set.univ ∧ ∀ i, Essential Set.univ prem q X Set.univ i := by
  have hdiff : ∀ i : Fin 2, (Set.univ : Set (Fin 2)) \ {i} = {1 - i} := by
    intro i; ext j; fin_cases i <;> fin_cases j <;> simp
  refine ⟨(isSupport_iff_single le_rfl both_exclude).2 fun i _ => ?_,
    fun i => ⟨trivial, both_exclude, ?_⟩⟩
  · rw [hdiff]; exact alone_fails _
  · rw [hdiff]; exact alone_fails _

end Synergy

/-! ### Finiteness is needed

Over an infinite catalogue an exclusion can have no support at all.  Then every premise lies, vacuously,
in every support while none is essential, and the relevant premises (none) do not exclude: the finite
statements `exists_support`, `essential_iff_forall_support` and `excludes_relevant` fail. -/

namespace Infinite

/-- Premise `n` admits the situations `m ≥ n`; the whole catalogue admits nothing. -/
def prem : ℕ → ℕ → Prop := fun n m => n ≤ m
def q : ℕ → Unit := fun _ => ()

theorem excludes_iff (S : Set ℕ) :
    Excludes Set.univ prem q Set.univ S ↔ ∀ m, ∃ n ∈ S, ¬ n ≤ m := by
  constructor
  · intro h m
    by_contra hc
    exact h m ⟨trivial, fun n hn => not_not.1 fun hle => hc ⟨n, hn, hle⟩⟩ trivial
  · intro h m hm _
    obtain ⟨n, hn, hnm⟩ := h m
    exact hnm (hm.2 n hn)

theorem catalogue_excludes : Excludes Set.univ prem q Set.univ Set.univ :=
  (excludes_iff _).2 fun m => ⟨m + 1, trivial, by omega⟩

/-- **No support.** -/
theorem no_support (S : Set ℕ) : ¬ IsSupport Set.univ prem q Set.univ Set.univ S := by
  rintro ⟨-, hx, hmin⟩
  obtain ⟨p, hp, -⟩ := (excludes_iff S).1 hx 0
  apply hmin (S \ {p}) (Set.sdiff_singleton_ssubset.2 hp)
  refine (excludes_iff _).2 fun m => ?_
  obtain ⟨n, hn, hnm⟩ := (excludes_iff S).1 hx (max m p)
  exact ⟨n, ⟨hn, fun h => by simp at h; omega⟩, by omega⟩

/-- **No premise is essential**, though each lies (vacuously) in every support. -/
theorem none_essential (p : ℕ) : ¬ Essential Set.univ prem q Set.univ Set.univ p ∧
    ∀ S, IsSupport Set.univ prem q Set.univ Set.univ S → p ∈ S := by
  refine ⟨?_, fun S hS => absurd hS (no_support S)⟩
  rintro ⟨-, -, h⟩
  apply h
  refine (excludes_iff _).2 fun m => ⟨m + p + 1, ⟨trivial, by simp; omega⟩, by omega⟩

/-- **The relevant premises do not exclude.** -/
theorem relevant_fails :
    ¬ Excludes Set.univ prem q Set.univ {p | p ∈ (Set.univ : Set ℕ) ∧ Relevant Set.univ prem q Set.univ Set.univ p} := by
  intro h
  obtain ⟨n, ⟨-, S, hS, -⟩, -⟩ := (excludes_iff _).1 h 0
  exact no_support S hS

end Infinite

/-! ## Executable: the deletion filter -/

section Shrink
variable {P : Type}

/-- **The deletion filter.**  Walk the candidates once; drop a premise when the test still holds of the
premises kept so far together with those not yet examined. -/
def shrink (test : List P → Bool) : List P → List P → List P
  | kept, [] => kept
  | kept, p :: rest => if test (kept ++ rest) then shrink test kept rest else shrink test (kept ++ [p]) rest

/-- A test is **monotone** when it is kept by adding premises. -/
def Mono (test : List P → Bool) : Prop := ∀ S T : List P, (∀ p ∈ S, p ∈ T) → test S = true → test T = true

theorem shrink_spec [DecidableEq P] {test : List P → Bool} (hm : Mono test) :
    ∀ (rest kept : List P), test (kept ++ rest) = true →
      (∀ x ∈ shrink test kept rest, x ∈ kept ∨ x ∈ rest) ∧ test (shrink test kept rest) = true ∧
        (∀ x ∈ kept, x ∈ shrink test kept rest) ∧
        ∀ x ∈ shrink test kept rest, x ∉ kept → test ((shrink test kept rest).filter (· ≠ x)) = false
  | [], kept, h => by
    refine ⟨fun x hx => Or.inl hx, by simpa [shrink] using h, fun x hx => hx, fun x hx hk => absurd hx hk⟩
  | p :: rest, kept, h => by
    by_cases ht : test (kept ++ rest) = true
    · have ih := shrink_spec hm rest kept ht
      simp only [shrink, ht, ite_true]
      refine ⟨fun x hx => ?_, ih.2.1, ih.2.2.1, ih.2.2.2⟩
      rcases ih.1 x hx with h' | h'
      · exact Or.inl h'
      · exact Or.inr (List.mem_cons_of_mem _ h')
    · have hf : test (kept ++ rest) = false := by simpa using ht
      have h' : test ((kept ++ [p]) ++ rest) = true := by simpa using h
      have ih := shrink_spec hm rest (kept ++ [p]) h'
      simp only [shrink, hf, Bool.false_eq_true, ite_false]
      refine ⟨fun x hx => ?_, ih.2.1, fun x hx => ih.2.2.1 x (List.mem_append_left _ hx), fun x hx hk => ?_⟩
      · rcases ih.1 x hx with h'' | h''
        · rcases List.mem_append.1 h'' with h3 | h3
          · exact Or.inl h3
          · simp only [List.mem_singleton] at h3; subst h3; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h'')
      · by_cases hxp : x = p
        · subst hxp
          -- the filtered result lies inside `kept ++ rest`, where the test failed
          by_contra hne
          have htrue : test ((shrink test (kept ++ [x]) rest).filter (· ≠ x)) = true := by simpa using hne
          apply ht
          refine hm _ _ (fun y hy => ?_) htrue
          rw [List.mem_filter] at hy
          have hyx : y ≠ x := by simpa using hy.2
          rcases ih.1 y hy.1 with h3 | h3
          · rcases List.mem_append.1 h3 with h4 | h4
            · exact List.mem_append_left _ h4
            · simp only [List.mem_singleton] at h4; exact absurd h4 hyx
          · exact List.mem_append_right _ h3
        · exact ih.2.2.2 x hx (fun h3 => by
            rcases List.mem_append.1 h3 with h4 | h4
            · exact hk h4
            · simp only [List.mem_singleton] at h4; exact hxp h4)

/-- **The filter keeps the test** and returns premises drawn from the catalogue. -/
theorem shrink_sound [DecidableEq P] {test : List P → Bool} (hm : Mono test) {C : List P}
    (h : test C = true) : test (shrink test [] C) = true ∧ ∀ x ∈ shrink test [] C, x ∈ C := by
  have := shrink_spec hm C [] (by simpa using h)
  exact ⟨this.2.1, fun x hx => (this.1 x hx).resolve_left (List.not_mem_nil)⟩

/-- **No premise of the result can be dropped.** -/
theorem shrink_minimal [DecidableEq P] {test : List P → Bool} (hm : Mono test) {C : List P}
    (h : test C = true) : ∀ x ∈ shrink test [] C, test ((shrink test [] C).filter (· ≠ x)) = false := by
  have := shrink_spec hm C [] (by simpa using h)
  exact fun x hx => this.2.2.2 x hx List.not_mem_nil

/-- **The counted twin of the filter**: the same result, together with the number of tests it runs. -/
def shrinkC (test : List P → Bool) : List P → List P → List P × Nat
  | kept, [] => (kept, 0)
  | kept, p :: rest =>
    let r := if test (kept ++ rest) then shrinkC test kept rest else shrinkC test (kept ++ [p]) rest
    (r.1, r.2 + 1)

theorem shrinkC_fst (test : List P → Bool) : ∀ (rest kept : List P),
    (shrinkC test kept rest).1 = shrink test kept rest
  | [], _ => rfl
  | p :: rest, kept => by
    simp only [shrinkC, shrink]
    split <;> exact shrinkC_fst test rest _

/-- **One test per candidate.** -/
theorem shrinkC_snd (test : List P → Bool) : ∀ (rest kept : List P), (shrinkC test kept rest).2 = rest.length
  | [], _ => rfl
  | p :: rest, kept => by
    simp only [shrinkC, List.length_cons]
    split <;> rw [shrinkC_snd test rest _]

end Shrink

/-! ## Executable exclusion over a listed background -/

section ListedExclusion
variable {M A P : Type}

/-- Exclusion, decided over a listed background with Boolean premises and a Boolean answer set. -/
def excludesB (bs : List M) (prem : P → M → Bool) (q : M → A) (X : A → Bool) (S : List P) : Bool :=
  bs.all fun m => !(S.all fun p => prem p m) || !(X (q m))

theorem excludesB_iff (bs : List M) (prem : P → M → Bool) (q : M → A) (X : A → Bool) (S : List P) :
    excludesB bs prem q X S = true ↔
      Excludes {m | m ∈ bs} (fun p m => prem p m = true) q {a | X a = true} {p | p ∈ S} := by
  simp only [excludesB, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Excludes, fam,
    Set.mem_ofPred_eq]
  constructor
  · intro h m ⟨hm, hS⟩ hX
    rcases h m hm with h1 | h1
    · rw [Bool.eq_false_iff] at h1; exact h1 (List.all_eq_true.2 hS)
    · rw [h1] at hX; exact Bool.false_ne_true hX
  · intro h m hm
    by_cases hS : (S.all fun p => prem p m) = true
    · right; rw [Bool.eq_false_iff]; exact h m ⟨hm, List.all_eq_true.1 hS⟩
    · left; simpa using hS

theorem excludesB_mono (bs : List M) (prem : P → M → Bool) (q : M → A) (X : A → Bool) :
    Mono (excludesB bs prem q X) := by
  intro S T hST h
  rw [excludesB_iff] at h ⊢
  exact h.mono fun p hp => hST p hp

/-- **The deletion filter computes a support** of an exclusion over a listed background. -/
theorem shrink_isSupport [DecidableEq P] (bs : List M) (prem : P → M → Bool) (q : M → A) (X : A → Bool)
    {C : List P} (h : excludesB bs prem q X C = true) :
    IsSupport {m | m ∈ bs} (fun p m => prem p m = true) q {a | X a = true} {p | p ∈ C}
      {p | p ∈ shrink (excludesB bs prem q X) [] C} := by
  have hm := excludesB_mono bs prem q X
  obtain ⟨hs, hsub⟩ := shrink_sound hm h
  refine (isSupport_iff_single (fun p hp => hsub p hp) ((excludesB_iff ..).1 hs)).2 fun p hp hx => ?_
  have := shrink_minimal hm h p hp
  rw [← Bool.not_eq_true, excludesB_iff] at this
  apply this
  refine hx.mono fun r hr => ?_
  simp only [Set.mem_ofPred_eq, List.mem_filter, decide_eq_true_eq] at hr ⊢
  exact ⟨hr.1, hr.2⟩

end ListedExclusion

end Cascade.Support
