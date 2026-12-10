import Mathlib

/-!
# B018: the least translation of labelled report states (future equivalence)

Mathlib-only.

A report state is a finite list of labelled literals over a type `X` of latent
points; its family is the set of points of a fixed base `B` satisfying every
literal; its observation is the image of the family under a fixed `π : X → Y`.
Operations: accept a content (`acc`), accept its negation (`neg`), withdraw a
label (`wd`, removes every literal carrying that label). Future equivalence
(`Fut`, as in card pg9r8kkf: equal observation after every finite word over an
alphabet; restated locally) is characterized:

* A1 `fut_accNeg_iff`: over accept/negate words, `Fut` is equality of families;
* A2 `fut_full_iff`: with withdrawal, `Fut` is equality of the families after
  removing every finite set of labels.

The pressure instance (`Latent`, `pressure`, `base` copied verbatim from
`Research/B018/PortTranslation.lean`, workspace `formal-b018-ports`, commit
2a5117b4, namespace `B018.Ports`) satisfies the separation hypothesis with node
reports and `π = Prod.snd`; item 5 of that file is revisited in section C.
-/

namespace B018.Least

/-! ## A. General setting -/

section General

variable {X Y L : Type*}

/-- A labelled literal: a content (a set of latent points) with a polarity. -/
structure Lit (L X : Type*) where
  label : L
  φ : Set X
  pol : Bool

/-- Where a literal holds: its content if positive, the complement if negative. -/
def Lit.holds (t : Lit L X) : Set X := if t.pol then t.φ else t.φᶜ

/-- A report state. -/
abbrev State (L X : Type*) := List (Lit L X)

/-- The family of a state: points of `B` satisfying every literal. -/
def Fam (B : Set X) (S : State L X) : Set X := {x | x ∈ B ∧ ∀ t ∈ S, x ∈ t.holds}

/-- The observation of a state: the `π`-image of its family. -/
def obs (B : Set X) (π : X → Y) (S : State L X) : Set Y := π '' Fam B S

/-- Operations on report states. -/
inductive Op (L X : Type*)
  | acc (l : L) (φ : Set X)
  | neg (l : L) (φ : Set X)
  | wd (l : L)

variable [DecidableEq L]

/-- One operation. `acc`/`neg` add a literal; `wd l` removes every literal labelled `l`. -/
def step : Op L X → State L X → State L X
  | .acc l φ, S => ⟨l, φ, true⟩ :: S
  | .neg l φ, S => ⟨l, φ, false⟩ :: S
  | .wd l, S => S.filter (fun t => decide (t.label ≠ l))

/-- Run a word, left to right. -/
def run : List (Op L X) → State L X → State L X
  | [], S => S
  | o :: w, S => run w (step o S)

/-- Future equivalence for the alphabet `A` (restated from card pg9r8kkf):
every finite word over `A` yields equal observations. -/
def Fut (B : Set X) (π : X → Y) (A : Op L X → Prop) (S S' : State L X) : Prop :=
  ∀ w : List (Op L X), (∀ o ∈ w, A o) → obs B π (run w S) = obs B π (run w S')

/-- Accept/negate operations with contents in `C`, any label; no withdrawal. -/
def AccNeg (C : Set (Set X)) : Op L X → Prop
  | .acc _ φ => φ ∈ C
  | .neg _ φ => φ ∈ C
  | .wd _ => False

/-- Accept/negate with contents in `C`, any label; withdrawal of any label. -/
def Full (C : Set (Set X)) : Op L X → Prop
  | .acc _ φ => φ ∈ C
  | .neg _ φ => φ ∈ C
  | .wd _ => True

/-- `C` separates families through `π`: the `π`-images of `F ∩ φ`, `φ ∈ C`,
determine any family `F ⊆ B`. -/
def Separating (B : Set X) (C : Set (Set X)) (π : X → Y) : Prop :=
  ∀ F F' : Set X, F ⊆ B → F' ⊆ B →
    (∀ φ ∈ C, π '' (F ∩ φ) = π '' (F' ∩ φ)) → F = F'

/-- Remove every literal whose label lies in `W`. -/
def remove (S : State L X) (W : Finset L) : State L X :=
  S.filter (fun t => decide (t.label ∉ W))

@[simp] lemma mem_remove (S : State L X) (W : Finset L) (t : Lit L X) :
    t ∈ remove S W ↔ t ∈ S ∧ t.label ∉ W := by
  simp [remove]

/-- Labels withdrawn somewhere in a word. -/
def wdSet : List (Op L X) → Finset L
  | [] => ∅
  | .wd l :: w => insert l (wdSet w)
  | .acc _ _ :: w => wdSet w
  | .neg _ _ :: w => wdSet w

/-- Literals added by a word and not withdrawn later in it. -/
def added : List (Op L X) → State L X
  | [] => []
  | .acc l φ :: w => (if l ∈ wdSet w then [] else [⟨l, φ, true⟩]) ++ added w
  | .neg l φ :: w => (if l ∈ wdSet w then [] else [⟨l, φ, false⟩]) ++ added w
  | .wd _ :: w => added w

/-- Normal form of a run: a word removes the labels it withdraws from the
starting state and adds a list of literals that does not depend on the state. -/
theorem mem_run (w : List (Op L X)) (S : State L X) (t : Lit L X) :
    t ∈ run w S ↔ (t ∈ S ∧ t.label ∉ wdSet w) ∨ t ∈ added w := by
  induction w generalizing S with
  | nil => simp [run, wdSet, added]
  | cons o w ih =>
    cases o with
    | acc l φ =>
      simp only [run, step, ih, wdSet, added, List.mem_cons, List.mem_append]
      by_cases hl : l ∈ wdSet w
      · simp only [hl, if_true, List.not_mem_nil, false_or]
        constructor
        · rintro (⟨rfl | h, h'⟩ | h)
          · exact absurd hl h'
          · exact Or.inl ⟨h, h'⟩
          · exact Or.inr h
        · rintro (⟨h, h'⟩ | h)
          · exact Or.inl ⟨Or.inr h, h'⟩
          · exact Or.inr h
      · simp only [hl, if_false, List.mem_singleton]
        constructor
        · rintro (⟨rfl | h, h'⟩ | h)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl ⟨h, h'⟩
          · exact Or.inr (Or.inr h)
        · rintro (⟨h, h'⟩ | rfl | h)
          · exact Or.inl ⟨Or.inr h, h'⟩
          · exact Or.inl ⟨Or.inl rfl, hl⟩
          · exact Or.inr h
    | neg l φ =>
      simp only [run, step, ih, wdSet, added, List.mem_cons, List.mem_append]
      by_cases hl : l ∈ wdSet w
      · simp only [hl, if_true, List.not_mem_nil, false_or]
        constructor
        · rintro (⟨rfl | h, h'⟩ | h)
          · exact absurd hl h'
          · exact Or.inl ⟨h, h'⟩
          · exact Or.inr h
        · rintro (⟨h, h'⟩ | h)
          · exact Or.inl ⟨Or.inr h, h'⟩
          · exact Or.inr h
      · simp only [hl, if_false, List.mem_singleton]
        constructor
        · rintro (⟨rfl | h, h'⟩ | h)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl ⟨h, h'⟩
          · exact Or.inr (Or.inr h)
        · rintro (⟨h, h'⟩ | rfl | h)
          · exact Or.inl ⟨Or.inr h, h'⟩
          · exact Or.inl ⟨Or.inl rfl, hl⟩
          · exact Or.inr h
    | wd l =>
      simp only [run, step, ih, wdSet, added, List.mem_filter, Finset.mem_insert,
        decide_eq_true_eq]
      tauto

/-- The constraint set of the added literals (no base). -/
def addedSet (w : List (Op L X)) : Set X := {x | ∀ t ∈ added w, x ∈ t.holds}

theorem Fam_run (B : Set X) (w : List (Op L X)) (S : State L X) :
    Fam B (run w S) = Fam B (remove S (wdSet w)) ∩ addedSet w := by
  ext x
  simp only [Fam, addedSet, Set.mem_inter_iff, Set.mem_setOf_eq, mem_run, mem_remove]
  constructor
  · rintro ⟨hB, h⟩
    exact ⟨⟨hB, fun t ht => h t (Or.inl ht)⟩, fun t ht => h t (Or.inr ht)⟩
  · rintro ⟨⟨hB, h1⟩, h2⟩
    refine ⟨hB, fun t ht => ?_⟩
    rcases ht with ht | ht
    · exact h1 t ht
    · exact h2 t ht

omit [DecidableEq L] in
lemma Fam_subset (B : Set X) (S : State L X) : Fam B S ⊆ B := fun _ hx => hx.1

@[simp] lemma remove_empty (S : State L X) : remove S ∅ = S := by
  simp [remove]

lemma wdSet_eq_empty_of_accNeg (C : Set (Set X)) :
    ∀ w : List (Op L X), (∀ o ∈ w, AccNeg C o) → wdSet w = ∅
  | [], _ => rfl
  | .acc _ _ :: w, h => wdSet_eq_empty_of_accNeg C w (fun o ho => h o (by simp [ho]))
  | .neg _ _ :: w, h => wdSet_eq_empty_of_accNeg C w (fun o ho => h o (by simp [ho]))
  | .wd l :: _, h => by
    have := h (.wd l) List.mem_cons_self
    simp [AccNeg] at this

omit [DecidableEq L] in
lemma Fam_cons_acc (B : Set X) (S : State L X) (l : L) (φ : Set X) :
    Fam B (⟨l, φ, true⟩ :: S) = Fam B S ∩ φ := by
  ext x
  simp only [Fam, Set.mem_inter_iff, Set.mem_setOf_eq, List.mem_cons, forall_eq_or_imp,
    Lit.holds, if_true]
  tauto

/-- Sufficiency for any alphabet: equal families after every finite removal
give future equivalence (no separation needed). -/
theorem fut_of_remove (B : Set X) (π : X → Y) (A : Op L X → Prop) {S S' : State L X}
    (h : ∀ W : Finset L, Fam B (remove S W) = Fam B (remove S' W)) :
    Fut B π A S S' := by
  intro w _
  simp only [obs, Fam_run, h]

/-- A1, easy half: over accept/negate words, equal families are future equivalent. -/
theorem fut_accNeg_of_Fam (B : Set X) (π : X → Y) (C : Set (Set X)) {S S' : State L X}
    (h : Fam B S = Fam B S') : Fut B π (AccNeg C) S S' := by
  intro w hw
  simp only [obs, Fam_run, wdSet_eq_empty_of_accNeg C w hw, remove_empty, h]

/-- A1. Without withdrawal, and with `C` separating, future equivalence over
accept/negate words with contents in `C` is equality of latent families. -/
theorem fut_accNeg_iff [Nonempty L] {B : Set X} {π : X → Y} {C : Set (Set X)}
    (hsep : Separating B C π) (S S' : State L X) :
    Fut B π (AccNeg C) S S' ↔ Fam B S = Fam B S' := by
  refine ⟨fun h => ?_, fut_accNeg_of_Fam B π C⟩
  obtain ⟨l⟩ := ‹Nonempty L›
  apply hsep _ _ (Fam_subset B S) (Fam_subset B S')
  intro φ hφ
  have := h [Op.acc l φ] (by simpa [AccNeg] using hφ)
  simpa [obs, run, step, Fam_cons_acc] using this

lemma wdSet_wds_acc (ls : List L) (l : L) (φ : Set X) :
    wdSet (ls.map Op.wd ++ [Op.acc l φ]) = ls.toFinset := by
  induction ls with
  | nil => simp [wdSet]
  | cons a ls ih => simp [wdSet, ih]

lemma added_wds_acc (ls : List L) (l : L) (φ : Set X) :
    added (ls.map Op.wd ++ [Op.acc l φ]) = [⟨l, φ, true⟩] := by
  induction ls with
  | nil => simp [added, wdSet]
  | cons a ls ih => simpa [added] using ih

/-- A2. With withdrawal of any label (state labels and fresh ones alike), and
`C` separating, future equivalence over the full alphabet is equality of the
families after removing every finite set of labels. No freshness assumption on
the labels used by `acc`/`neg` is needed. -/
theorem fut_full_iff [Nonempty L] {B : Set X} {π : X → Y} {C : Set (Set X)}
    (hsep : Separating B C π) (S S' : State L X) :
    Fut B π (Full C) S S' ↔
      ∀ W : Finset L, Fam B (remove S W) = Fam B (remove S' W) := by
  refine ⟨fun h W => ?_, fut_of_remove B π _⟩
  obtain ⟨l⟩ := ‹Nonempty L›
  apply hsep _ _ (Fam_subset B _) (Fam_subset B _)
  intro φ hφ
  have hw : ∀ o ∈ W.toList.map Op.wd ++ [Op.acc l φ], Full C o := by
    intro o ho
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at ho
    rcases ho with ⟨a, -, rfl⟩ | rfl
    · trivial
    · exact hφ
  have := h _ hw
  simp only [obs, Fam_run, wdSet_wds_acc, Finset.toList_toFinset] at this
  have hA : addedSet (X := X) (W.toList.map Op.wd ++ [Op.acc l φ]) = φ := by
    ext x; simp [addedSet, added_wds_acc, Lit.holds]
  rwa [hA] at this

/-- Corollary: full-alphabet future equivalence implies the accept/negate one. -/
theorem fut_accNeg_of_full {B : Set X} {π : X → Y} {C : Set (Set X)} {S S' : State L X}
    (h : Fut B π (Full C) S S') : Fut B π (AccNeg C) S S' := by
  intro w hw
  apply h w
  intro o ho
  have := hw o ho
  cases o <;> simp_all [AccNeg, Full]

/-- Adding a literal that is implied by a literal already present under the
same label changes nothing, for any alphabet. -/
theorem fut_cons_of_dup (B : Set X) (π : X → Y) (A : Op L X → Prop) (S : State L X)
    (t : Lit L X) (h : ∃ t' ∈ S, t'.label = t.label ∧ t'.holds ⊆ t.holds) :
    Fut B π A S (t :: S) := by
  obtain ⟨t', ht', hl, hsub⟩ := h
  apply fut_of_remove
  intro W
  ext x
  simp only [Fam, Set.mem_setOf_eq, mem_remove, List.mem_cons]
  constructor
  · rintro ⟨hB, hx⟩
    refine ⟨hB, ?_⟩
    rintro u ⟨rfl | hu, hW⟩
    · exact hsub (hx t' ⟨ht', hl ▸ hW⟩)
    · exact hx u ⟨hu, hW⟩
  · rintro ⟨hB, hx⟩
    exact ⟨hB, fun u ⟨hu, hW⟩ => hx u ⟨Or.inr hu, hW⟩⟩

/-- Separation from fibres: if `C` contains every fibre of a map `σ` such that
`(σ, π)` is injective, then `C` separates through `π`. -/
theorem separating_of_fibres {Z : Type*} (B : Set X) (C : Set (Set X)) (π : X → Y)
    (σ : X → Z) (hinj : ∀ x y, σ x = σ y → π x = π y → x = y)
    (hC : ∀ z, {x | σ x = z} ∈ C) : Separating B C π := by
  intro F F' _ _ h
  have key : ∀ G G' : Set X, (∀ φ ∈ C, π '' (G ∩ φ) = π '' (G' ∩ φ)) → G ⊆ G' := by
    intro G G' hG x hx
    have hm : π x ∈ π '' (G ∩ {y | σ y = σ x}) := ⟨x, ⟨hx, rfl⟩, rfl⟩
    rw [hG _ (hC (σ x))] at hm
    obtain ⟨y, ⟨hy, hσ⟩, hπ⟩ := hm
    rwa [← hinj y x hσ hπ]
  exact Set.Subset.antisymm (key F F' h) (key F' F (fun φ hφ => (h φ hφ).symm))

end General

/-! ## B. The pressure instance -/

section Pressure

/-- Copied verbatim from `B018.Ports.Latent` (workspace `formal-b018-ports`). -/
abbrev Latent := ℝ × (Fin 3 → ℝ)

/-- Copied verbatim from `B018.Ports.pressure`. -/
def pressure (x : Latent) : Fin 4 → ℝ :=
  ![x.1, x.1 - x.2 0, x.1 - x.2 0 - x.2 1, x.1 - x.2 0 - x.2 1 - x.2 2]

/-- Copied verbatim from `B018.Ports.base`. -/
def base : Set Latent := {x | ∀ i, 0 ≤ x.2 i}

/-- Node-report contents `{pressure x k = r}`, together with `True`. -/
def nodeReports : Set (Set Latent) :=
  insert Set.univ {φ | ∃ k r, φ = {x | pressure x k = r}}

/-- B. Node reports separate latent families through `Prod.snd`: accepting
`node0 = r` for every `r` recovers each slice. -/
theorem pressure_separating : Separating base nodeReports Prod.snd :=
  separating_of_fibres base nodeReports Prod.snd (fun x => pressure x 0)
    (fun x y h1 h2 => Prod.ext (by simpa [pressure] using h1) h2)
    (fun r => Set.mem_insert_of_mem _ ⟨0, r, rfl⟩)

/-- B, without withdrawal: for labelled report states over `base` (any label
type), future equivalence over node-report acceptances/negations is equality
of latent families. -/
theorem pressure_fut_accNeg_iff {L : Type*} [DecidableEq L] [Nonempty L]
    (S S' : State L Latent) :
    Fut base Prod.snd (AccNeg nodeReports) S S' ↔ Fam base S = Fam base S' :=
  fut_accNeg_iff pressure_separating S S'

/-- B, with withdrawal: the A2 characterization in the pressure setting. -/
theorem pressure_fut_full_iff {L : Type*} [DecidableEq L] [Nonempty L]
    (S S' : State L Latent) :
    Fut base Prod.snd (Full nodeReports) S S' ↔
      ∀ W : Finset L, Fam base (remove S W) = Fam base (remove S' W) :=
  fut_full_iff pressure_separating S S'

end Pressure

/-! ## C. Item 5 of `B018.Ports` revisited -/

section Item5

inductive Label | a | b | c | e | f
  deriving DecidableEq

/-- What a labelled report speaks about (as in `B018.Ports.Quantity`). -/
inductive Quantity
  | node (k : Fin 4)
  | valveDrop

def Quantity.eval : Quantity → Latent → ℝ
  | .node k, x => pressure x k
  | .valveDrop, x => x.2 2

/-- A positive labelled report `q = v`. -/
def rep (l : Label) (q : Quantity) (v : ℝ) : Lit Label Latent :=
  ⟨l, {x | q.eval x = v}, true⟩

def ra : Lit Label Latent := rep .a (.node 0) 60
def rb : Lit Label Latent := rep .b (.node 2) 20
def rc : Lit Label Latent := rep .c (.node 3) 8
def re : Lit Label Latent := rep .e .valveDrop 12
def rf : Lit Label Latent := rep .f (.node 0) 60

def R : State Label Latent := [ra, rb, rc]
/-- `R` plus `e : valve drop = 12`. -/
def R' : State Label Latent := re :: R
/-- `R` plus `f : node0 = 60` (duplicate support under a new label). -/
def R'' : State Label Latent := rf :: R
/-- `R` plus `a : node0 = 60` (duplicate under the same label `a`). -/
def Ra : State Label Latent := ra :: R

lemma mem_Fam_iff (S : State Label Latent) (x : Latent) :
    x ∈ Fam base S ↔ (∀ i, 0 ≤ x.2 i) ∧ ∀ t ∈ S, x ∈ t.holds := Iff.rfl

theorem Fam_R_eq_R' : Fam base R = Fam base R' := by
  ext x
  simp only [mem_Fam_iff, R, R', ra, rb, rc, re, rep, Lit.holds, if_true,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Set.mem_setOf_eq, Quantity.eval, pressure, Matrix.cons_val]
  constructor
  · rintro ⟨hb, h0, h2, h3⟩; exact ⟨hb, by linarith, h0, h2, h3⟩
  · rintro ⟨hb, -, h0, h2, h3⟩; exact ⟨hb, h0, h2, h3⟩

theorem Fam_R_eq_R'' : Fam base R = Fam base R'' := by
  ext x
  simp only [mem_Fam_iff, R, R'', ra, rb, rc, rf, rep, Lit.holds, if_true,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Set.mem_setOf_eq, Quantity.eval]
  constructor
  · rintro ⟨hb, h0, h2, h3⟩; exact ⟨hb, h0, h0, h2, h3⟩
  · rintro ⟨hb, -, h0, h2, h3⟩; exact ⟨hb, h0, h2, h3⟩

/-- `R` and `R'` are not future equivalent: withdraw `b`. -/
theorem not_fut_R_R' : ¬ Fut base Prod.snd (Full nodeReports) R R' := by
  intro h
  have hw := h [Op.wd .b] (by simp [Full])
  have hm : (![52, 0, 0] : Fin 3 → ℝ) ∈ obs base Prod.snd (run [Op.wd .b] R) := by
    refine ⟨(60, ![52, 0, 0]), ?_, rfl⟩
    simp only [run, step, R, mem_Fam_iff, List.mem_filter, List.mem_cons,
      List.not_mem_nil, or_false]
    refine ⟨fun i => by fin_cases i <;> simp, ?_⟩
    rintro t ⟨rfl | rfl | rfl, ht⟩
    · simp [ra, rep, Lit.holds, Quantity.eval, pressure]
    · simp [rb, rep] at ht
    · simp [rc, rep, Lit.holds, Quantity.eval, pressure]; norm_num
  rw [hw] at hm
  obtain ⟨y, hy, hyd⟩ := hm
  have he : y ∈ re.holds := hy.2 re (by simp [run, step, R', re, rep])
  simp only [re, rep, Lit.holds, if_true, Set.mem_setOf_eq, Quantity.eval] at he
  rw [hyd] at he
  norm_num at he

/-- `R` and `R''` are not future equivalent: withdraw `a`. -/
theorem not_fut_R_R'' : ¬ Fut base Prod.snd (Full nodeReports) R R'' := by
  intro h
  have hw := h [Op.wd .a] (by simp [Full])
  have hm : (![50, 30, 12] : Fin 3 → ℝ) ∈ obs base Prod.snd (run [Op.wd .a] R) := by
    refine ⟨(100, ![50, 30, 12]), ?_, rfl⟩
    simp only [run, step, R, mem_Fam_iff, List.mem_filter, List.mem_cons,
      List.not_mem_nil, or_false]
    refine ⟨fun i => by fin_cases i <;> simp, ?_⟩
    rintro t ⟨rfl | rfl | rfl, ht⟩
    · simp [ra, rep] at ht
    · simp [rb, rep, Lit.holds, Quantity.eval, pressure]; norm_num
    · simp [rc, rep, Lit.holds, Quantity.eval, pressure]; norm_num
  rw [hw] at hm
  obtain ⟨y, hy, hyd⟩ := hm
  have hf : y ∈ rf.holds := hy.2 rf (by simp [run, step, R'', rf, rep])
  have hb : y ∈ rb.holds := hy.2 rb (by simp [run, step, R'', R, rb, rep])
  simp only [rf, rb, rep, Lit.holds, if_true, Set.mem_setOf_eq, Quantity.eval,
    pressure] at hf hb
  rw [hyd] at hf hb
  simp at hf hb
  linarith

/-- `R` and `R ∪ {a : node0 = 60}` (duplicate under the same label) are future
equivalent, for every alphabet. -/
theorem fut_R_Ra (A : Op Label Latent → Prop) : Fut base Prod.snd A R Ra :=
  fut_cons_of_dup base Prod.snd A R ra ⟨ra, by simp [R], rfl, le_rfl⟩

/-- Contrast: without withdrawal, `R` and `R'` (and `R`, `R''`) are future equivalent. -/
theorem fut_accNeg_R_R' : Fut base Prod.snd (AccNeg nodeReports) R R' :=
  fut_accNeg_of_Fam _ _ _ Fam_R_eq_R'

theorem fut_accNeg_R_R'' : Fut base Prod.snd (AccNeg nodeReports) R R'' :=
  fut_accNeg_of_Fam _ _ _ Fam_R_eq_R''

end Item5

end B018.Least
