import ASIMath.TimedInput.Joint

/-!
# ASIDyn.Dynamics02.Math.Word — event-free segment words, named witnesses and one carrier

Module path `ASIDyn.Dynamics02.Math.Word` (Governor layout clarification for Dynamics02, so that the private leaves lie
outside the accepted library's `ASIMath.+` glob).  Declarations stay in the namespace `ASIMath.Dynamics.TimeSubdivision`.

STATUS: Private candidate of the isolated ASI extension (Dynamics02; not accepted, not promoted; Cascade
unchanged).  Real time, as in `ASIMath.TimedInput`; generic over a dynamics `D : Dyn ℝ V` and a retained
description `π : V → K`.  No physics.

## Convention for an interval history

A **segment word** `w : SegWord K` is a finite list of `(end time, retained profile)` read from a supplied
start time `a`: the first profile is kept on `[a, b₁]`, the next on `[b₁, b₂]`, and so on.  Every cell is a
CLOSED interval; a cut time belongs to both neighbouring cells.  `pieces a w` is the corresponding list of
existing `KPiece.seg` pieces (no events), chained in time from `a` to `endT a w` (`pieces_kchain`).
`Asc a w` says the cuts strictly increase from `a`, so a nonempty ascending word has positive span
(`asc_lt_endT`).  The **one-instant case is the empty word**: `endT a [] = a`, and the existing
`Realizes D π [] x y` is `x = y ∧ D.Φ x`, the formed unit.  It is included in the type, not excluded.

## Three presentations of one realization

* `Realizes D π (pieces a w) x y` (existing): a witness segment per piece exists, consecutive witnesses
  sharing one present.  The witnesses and the cut presents are existentially hidden.
* `WReal D π a w ps x y` (**named witnesses**): the same conditions with the witness behaviours listed as
  `ps`.  The cut present between consecutive pieces is the actual value `p b` of the earlier witness, which
  the later witness must start from.
* `Carries D π g a w` (**one carrier**): a single behaviour `g` is an admissible segment on every cell and
  keeps the supplied profile there.  Its cut presents are the values `g b`.

`wreal_realizes` and `realizes_wreal` connect the first two.  `wagree_present` is the explicit statement
that a behaviour agreeing with the named witnesses has, at every time of every cell, the value of that
cell's supplied witness (`wcell_of_cell` supplies the witness of a cell).  `wreal_glue` glues named witnesses through
their actual junctions (`glueW`, by the existing `join`) into a carrier that agrees with every witness on
that witness's own closed cell (`WAgree`), and keeps the supplied start and end.  `carries_wreal` returns
from a carrier to named witnesses.  `carries_iff_realizes` is the resulting equivalence at fixed endpoints.

Reused: `Realizes`, `KPiece`, `KChain`, `Agree`, `join`, `join_le`, `join_ge`, `ILaw.ext`.  New: the word
type, the two witness-keeping presentations and their correspondence.  Nothing here uses an event branch.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ASIMath.Dynamics.TimeSubdivision

open ASIMath ASIMath.TimedInput

noncomputable section

/-! ## Cut lists and words -/

/-- The end of a list of successive cut times read from `a` (the start itself for the empty list). -/
def endL : ℝ → List ℝ → ℝ
  | a, [] => a
  | _, b :: bs => endL b bs

/-- Strictly increasing cut times after `a`. -/
def AscL : ℝ → List ℝ → Prop
  | _, [] => True
  | a, b :: bs => a < b ∧ AscL b bs

theorem ascL_le_endL : ∀ {bs : List ℝ} {a : ℝ}, AscL a bs → a ≤ endL a bs
  | [], _, _ => le_refl _
  | _ :: _, _, h => le_trans (le_of_lt h.1) (ascL_le_endL h.2)

theorem ascL_lt_endL : ∀ {bs : List ℝ} {a : ℝ}, AscL a bs → bs ≠ [] → a < endL a bs
  | [], _, _, hne => absurd rfl hne
  | _ :: _, _, h, _ => lt_of_lt_of_le h.1 (ascL_le_endL h.2)

/-- Every listed cut lies strictly after the start. -/
theorem ascL_lt_mem : ∀ {bs : List ℝ} {a : ℝ}, AscL a bs → ∀ b ∈ bs, a < b
  | [], _, _, _, hb => by simp at hb
  | c :: bs, a, h, b, hb => by
      rcases List.mem_cons.1 hb with rfl | hb'
      · exact h.1
      · exact lt_trans h.1 (ascL_lt_mem h.2 b hb')

/-- An event-free **segment word**: successive `(end time, retained profile)` from a supplied start. -/
abbrev SegWord (K : Type) : Type := List (ℝ × (ℝ → K))

section Word

variable {K : Type}

/-- The cut times of a word (its segment ends, in order). -/
def cuts (w : SegWord K) : List ℝ := w.map Prod.fst

@[simp] theorem cuts_nil : cuts ([] : SegWord K) = [] := rfl

@[simp] theorem cuts_cons (b : ℝ) (q : ℝ → K) (w : SegWord K) : cuts ((b, q) :: w) = b :: cuts w := rfl

/-- The end time of the word started at `a`. -/
abbrev endT (a : ℝ) (w : SegWord K) : ℝ := endL a (cuts w)

/-- The cuts of the word strictly increase from `a`. -/
abbrev Asc (a : ℝ) (w : SegWord K) : Prop := AscL a (cuts w)

/-- The existing segment pieces of the word started at `a`. -/
def pieces : ℝ → SegWord K → List (KPiece ℝ K)
  | _, [] => []
  | a, (b, q) :: w => KPiece.seg a b q :: pieces b w

theorem asc_le_endT {w : SegWord K} {a : ℝ} (h : Asc a w) : a ≤ endT a w := ascL_le_endL h

/-- A nonempty ascending word has positive span. -/
theorem asc_lt_endT {w : SegWord K} {a : ℝ} (h : Asc a w) (hne : w ≠ []) : a < endT a w := by
  refine ascL_lt_endL h ?_
  intro hc
  cases w with
  | nil => exact hne rfl
  | cons c w => simp [cuts] at hc

/-- An ascending word with zero span is the empty word (the one-instant case). -/
theorem asc_endT_eq_start {w : SegWord K} {a : ℝ} (h : Asc a w) (he : endT a w = a) : w = [] := by
  by_contra hne
  exact absurd he (ne_of_gt (asc_lt_endT h hne))

/-- The pieces of a word are chained in time from its start to its end. -/
theorem pieces_kchain : ∀ (w : SegWord K) (a : ℝ), KChain a (pieces a w) (endT a w)
  | [], _ => rfl
  | (_, _) :: w, _ => ⟨rfl, pieces_kchain w _⟩

/-- `Cell a w s e q`: the closed interval `[s, e]` with profile `q` is one of the segments of the word `w`
started at `a`. -/
def Cell : ℝ → SegWord K → ℝ → ℝ → (ℝ → K) → Prop
  | _, [], _, _, _ => False
  | a, (b, q) :: w, s, e, r => (s = a ∧ e = b ∧ r = q) ∨ Cell b w s e r

/-- A cell of an ascending word has positive length and lies inside the span. -/
theorem cell_span : ∀ {w : SegWord K} {a s e : ℝ} {r : ℝ → K}, Asc a w → Cell a w s e r →
    a ≤ s ∧ s < e ∧ e ≤ endT a w
  | [], _, _, _, _, _, hc => False.elim hc
  | (b, q) :: w, a, s, e, r, h, hc => by
      rcases hc with ⟨rfl, rfl, -⟩ | hc
      · exact ⟨le_refl _, h.1, asc_le_endT (w := w) h.2⟩
      · obtain ⟨h1, h2, h3⟩ := cell_span (w := w) h.2 hc
        exact ⟨le_trans (le_of_lt h.1) h1, h2, h3⟩

/-- **The cells cover the span.**  Every instant of the span of a nonempty ascending word lies in one of
its closed cells. -/
theorem cell_cover : ∀ {w : SegWord K} {a t : ℝ}, Asc a w → w ≠ [] → a ≤ t → t ≤ endT a w →
    ∃ s e r, Cell a w s e r ∧ s ≤ t ∧ t ≤ e
  | [], _, _, _, hne, _, _ => absurd rfl hne
  | (b, q) :: w, a, t, h, _, h1, h2 => by
      by_cases htb : t ≤ b
      · exact ⟨a, b, q, Or.inl ⟨rfl, rfl, rfl⟩, h1, htb⟩
      · have hbt : b ≤ t := le_of_lt (not_le.mp htb)
        have hne : w ≠ [] := by
          rintro rfl
          exact htb h2
        obtain ⟨s, e, r, hc, hs, he⟩ := cell_cover (w := w) h.2 hne hbt h2
        exact ⟨s, e, r, Or.inr hc, hs, he⟩

/-- The word with ONE profile on every cell of a cut list (a single profile presented on a partition). -/
def constWord (q : ℝ → K) (bs : List ℝ) : SegWord K := bs.map (fun b => (b, q))

theorem cuts_constWord (q : ℝ → K) : ∀ bs : List ℝ, cuts (constWord q bs) = bs
  | [] => rfl
  | b :: bs => congrArg (List.cons b) (cuts_constWord q bs)

end Word

/-! ## Named witnesses -/

section Witness

variable {V K : Type}

/-- **A realization with named witnesses.**  `ps` lists one witness behaviour per piece: each is an
admissible `D`-segment on its closed cell with the supplied retained profile, the first starts at `x`, and
each later witness starts at the ACTUAL end present `p b` of the one before it. -/
def WReal (D : Dyn ℝ V) (π : V → K) : ℝ → SegWord K → List (ℝ → V) → V → V → Prop
  | _, [], [], x, y => x = y ∧ D.Φ x
  | a, (b, q) :: w, p :: ps, x, y =>
      a ≤ b ∧ D.L.Adm a b p ∧ p a = x ∧ Agree a b (fun t => π (p t)) q ∧ WReal D π b w ps (p b) y
  | _, [], _ :: _, _, _ => False
  | _, _ :: _, [], _, _ => False

variable {D : Dyn ℝ V} {π : V → K}

/-- Named witnesses give the existing existential realization of the word's pieces. -/
theorem wreal_realizes : ∀ {w : SegWord K} {ps : List (ℝ → V)} {a : ℝ} {x y : V},
    WReal D π a w ps x y → Realizes D π (pieces a w) x y
  | [], [], _, _, _, h => h
  | (_, _) :: _, p :: _, _, _, _, h => by
      obtain ⟨hab, hp, hpa, hag, hR⟩ := h
      exact ⟨p, hab, hp, hpa, hag, wreal_realizes hR⟩
  | [], _ :: _, _, _, _, h => False.elim h
  | _ :: _, [], _, _, _, h => False.elim h

/-- An existing realization of the word's pieces has named witnesses. -/
theorem realizes_wreal : ∀ {w : SegWord K} {a : ℝ} {x y : V},
    Realizes D π (pieces a w) x y → ∃ ps : List (ℝ → V), WReal D π a w ps x y
  | [], _, _, _, h => ⟨[], h⟩
  | (_, _) :: w, _, _, _, h => by
      obtain ⟨p, hab, hp, hpa, hag, hR⟩ := h
      obtain ⟨ps, hps⟩ := realizes_wreal (w := w) hR
      exact ⟨p :: ps, hab, hp, hpa, hag, hps⟩

/-- **The one-instant case.**  A realization of the empty word is exactly the existing formed unit: the
start and end presents coincide and are formed. -/
theorem instant_realizes_iff {a : ℝ} {x y : V} :
    Realizes D π (pieces a ([] : SegWord K)) x y ↔ x = y ∧ D.Φ x :=
  Iff.rfl

/-- `WCell a w ps s e q p`: `[s, e]` is a cell of the word with supplied profile `q` and named witness `p`. -/
def WCell : ℝ → SegWord K → List (ℝ → V) → ℝ → ℝ → (ℝ → K) → (ℝ → V) → Prop
  | a, (b, q) :: w, p :: ps, s, e, r, m => (s = a ∧ e = b ∧ r = q ∧ m = p) ∨ WCell b w ps s e r m
  | _, [], _, _, _, _, _ => False
  | _, _ :: _, [], _, _, _, _ => False

/-- `WAgree g a w ps`: the behaviour `g` agrees with every named witness on that witness's closed cell. -/
def WAgree (g : ℝ → V) : ℝ → SegWord K → List (ℝ → V) → Prop
  | a, (b, _) :: w, p :: ps => Agree a b g p ∧ WAgree g b w ps
  | _, [], _ => True
  | _, _ :: _, [] => True

/-- Cell-by-cell reading of `WAgree`: on each cell the behaviour is the named witness of that cell. -/
theorem wagree_cell {g : ℝ → V} : ∀ {w : SegWord K} {ps : List (ℝ → V)} {a s e : ℝ} {r : ℝ → K}
    {m : ℝ → V}, WAgree g a w ps → WCell a w ps s e r m → Agree s e g m
  | (_, _) :: w, _ :: ps, _, _, _, _, _, h, hc => by
      rcases hc with ⟨rfl, rfl, -, rfl⟩ | hc
      · exact h.1
      · exact wagree_cell (w := w) (ps := ps) h.2 hc
  | [], _, _, _, _, _, _, _, hc => False.elim hc
  | _ :: _, [], _, _, _, _, _, _, hc => False.elim hc

/-- `WAgree` reads the behaviour only from the start on, along a realized word. -/
theorem wagree_congr {g g' : ℝ → V} : ∀ {w : SegWord K} {ps : List (ℝ → V)} {a : ℝ} {x y : V},
    WReal D π a w ps x y → (∀ t, a ≤ t → g t = g' t) → WAgree g a w ps → WAgree g' a w ps
  | (_, _) :: w, _ :: ps, _, _, _, h, he, hg => by
      obtain ⟨hab, -, -, -, hR⟩ := h
      exact ⟨fun t h1 h2 => (he t h1).symm.trans (hg.1 t h1 h2),
        wagree_congr (w := w) (ps := ps) hR (fun t ht => he t (le_trans hab ht)) hg.2⟩
  | [], [], _, _, _, _, _, _ => trivial
  | [], _ :: _, _, _, _, _, _, _ => trivial
  | _ :: _, [], _, _, _, _, _, _ => trivial

/-- A realized word runs forward: its start is no later than its end. -/
theorem wreal_le_endT : ∀ {w : SegWord K} {ps : List (ℝ → V)} {a : ℝ} {x y : V},
    WReal D π a w ps x y → a ≤ endT a w
  | [], [], _, _, _, _ => le_refl _
  | (_, _) :: w, _ :: ps, _, _, _, h => le_trans h.1 (wreal_le_endT (w := w) (ps := ps) h.2.2.2.2)
  | [], _ :: _, _, _, _, h => False.elim h
  | _ :: _, [], _, _, _, h => False.elim h

/-- Every cell of a realized word has its named witness. -/
theorem wcell_of_cell : ∀ {w : SegWord K} {ps : List (ℝ → V)} {a : ℝ} {x y : V} {s e : ℝ}
    {r : ℝ → K}, WReal D π a w ps x y → Cell a w s e r → ∃ m, WCell a w ps s e r m
  | [], [], _, _, _, _, _, _, _, hc => False.elim hc
  | (_, _) :: w, p :: ps, _, _, _, _, _, _, h, hc => by
      rcases hc with ⟨rfl, rfl, rfl⟩ | hc
      · exact ⟨p, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
      · obtain ⟨m, hm⟩ := wcell_of_cell (w := w) (ps := ps) h.2.2.2.2 hc
        exact ⟨m, Or.inr hm⟩
  | [], _ :: _, _, _, _, _, _, _, h, _ => False.elim h
  | _ :: _, [], _, _, _, _, _, _, h, _ => False.elim h

/-- **The present at any time of any cell is that cell's supplied witness there.**  If `g` agrees with the
named witnesses of a realized word, then for every cell `[s, e]` of the word there is the named witness `m`
of that cell, and `g τ = m τ` for every `τ` of the closed cell.  A time `τ` inserted as a new cut inside
`[s, e]` therefore has present `m τ`; a pre-existing cut `τ = e` has present `m e`, which is also the next
witness's start because `WReal` threads it. -/
theorem wagree_present {g : ℝ → V} {w : SegWord K} {ps : List (ℝ → V)} {a : ℝ} {x y : V}
    (h : WReal D π a w ps x y) (hg : WAgree g a w ps) {s e : ℝ} {r : ℝ → K} (hc : Cell a w s e r) :
    ∃ m, WCell a w ps s e r m ∧ ∀ τ, s ≤ τ → τ ≤ e → g τ = m τ := by
  obtain ⟨m, hm⟩ := wcell_of_cell h hc
  exact ⟨m, hm, wagree_cell hg hm⟩

/-- `WAgree` reads the behaviour only on the span of a realized word. -/
theorem wagree_congr_span {g g' : ℝ → V} : ∀ {w : SegWord K} {ps : List (ℝ → V)} {a : ℝ} {x y : V},
    WReal D π a w ps x y → (∀ t, a ≤ t → t ≤ endT a w → g t = g' t) → WAgree g a w ps →
      WAgree g' a w ps
  | (_, _) :: w, _ :: ps, _, _, _, h, he, hg => by
      obtain ⟨hab, -, -, -, hR⟩ := h
      have hbe := wreal_le_endT hR
      exact ⟨fun t h1 h2 => (he t h1 (le_trans h2 hbe)).symm.trans (hg.1 t h1 h2),
        wagree_congr_span (w := w) (ps := ps) hR (fun t ht ht' => he t (le_trans hab ht) ht') hg.2⟩
  | [], [], _, _, _, _, _, _ => trivial
  | [], _ :: _, _, _, _, _, _, _ => trivial
  | _ :: _, [], _, _, _, _, _, _ => trivial

/-- Two behaviours that agree with the same named witnesses of a nonempty realized word agree on its
whole span. -/
theorem wagree_unique {g g' : ℝ → V} : ∀ {w : SegWord K} {ps : List (ℝ → V)} {a : ℝ} {x y : V},
    WReal D π a w ps x y → w ≠ [] → WAgree g a w ps → WAgree g' a w ps →
      ∀ t, a ≤ t → t ≤ endT a w → g t = g' t
  | [], _, _, _, _, _, hne, _, _ => absurd rfl hne
  | (b, _) :: w, _ :: ps, _, _, _, h, _, hg, hg' => by
      intro t h1 h2
      by_cases ht : t ≤ b
      · exact (hg.1 t h1 ht).trans (hg'.1 t h1 ht).symm
      · have hbt : b ≤ t := le_of_lt (not_le.mp ht)
        by_cases hne : w = []
        · subst hne
          exact absurd h2 ht
        · exact wagree_unique (w := w) (ps := ps) h.2.2.2.2 hne hg.2 hg'.2 t hbt h2
  | _ :: _, [], _, _, _, h, _, _, _ => False.elim h

/-- A behaviour agrees with itself as the witness of every cell. -/
theorem wagree_self (g : ℝ → V) : ∀ (w : SegWord K) (a : ℝ), WAgree g a w (List.replicate w.length g)
  | [], _ => trivial
  | (_, _) :: w, _ => ⟨fun _ _ _ => rfl, wagree_self g w _⟩

end Witness

/-! ## One carrier -/

section Carrier

variable {V K : Type}

/-- **One carrier of a word.**  The single behaviour `g` is an admissible `D`-segment on every closed cell
and has the supplied retained profile there.  The present at every cut time `b` is the value `g b`, shared
by the two neighbouring cells because it is one function.  For the empty word the present is formed. -/
def Carries (D : Dyn ℝ V) (π : V → K) (g : ℝ → V) : ℝ → SegWord K → Prop
  | a, [] => D.Φ (g a)
  | a, (b, q) :: w => a ≤ b ∧ D.L.Adm a b g ∧ Agree a b (fun t => π (g t)) q ∧ Carries D π g b w

variable {D : Dyn ℝ V} {π : V → K}

theorem carries_le_endT {g : ℝ → V} : ∀ {w : SegWord K} {a : ℝ}, Carries D π g a w → a ≤ endT a w
  | [], _, _ => le_refl _
  | (_, _) :: w, _, h => le_trans h.1 (carries_le_endT (w := w) h.2.2.2)

/-- `Carries` reads the behaviour only from the start on. -/
theorem carries_congr {g g' : ℝ → V} : ∀ {w : SegWord K} {a : ℝ}, (∀ t, a ≤ t → g t = g' t) →
    Carries D π g a w → Carries D π g' a w
  | [], a, he, h => by
      show D.Φ (g' a)
      rw [← he a (le_refl a)]
      exact h
  | (_, q) :: w, _, he, h => by
      obtain ⟨hab, hp, hag, hR⟩ := h
      refine ⟨hab, D.L.ext (fun t h1 _ => he t h1) hp, fun t h1 h2 => ?_,
        carries_congr (w := w) (fun t ht => he t (le_trans hab ht)) hR⟩
      show π (g' t) = q t
      rw [← he t h1]
      exact hag t h1 h2

/-- The presents of a carrier are formed throughout the span. -/
theorem carries_formed {g : ℝ → V} : ∀ {w : SegWord K} {a t : ℝ}, Carries D π g a w → a ≤ t →
    t ≤ endT a w → D.Φ (g t)
  | [], a, t, h, h1, h2 => by
      have e : t = a := le_antisymm h2 h1
      rw [e]
      exact h
  | (b, _) :: w, _, t, h, h1, h2 => by
      by_cases htb : t ≤ b
      · exact D.formed h.2.1 t h1 htb
      · exact carries_formed (w := w) h.2.2.2 (le_of_lt (not_le.mp htb)) h2

/-- A carrier gives named witnesses: the same behaviour on every cell, from `g a` to `g (endT a w)`. -/
theorem carries_wreal {g : ℝ → V} : ∀ {w : SegWord K} {a : ℝ}, Carries D π g a w →
    WReal D π a w (List.replicate w.length g) (g a) (g (endT a w))
  | [], _, h => ⟨rfl, h⟩
  | (_, _) :: w, _, h => ⟨h.1, h.2.1, rfl, h.2.2.1, carries_wreal (w := w) h.2.2.2⟩

/-- A carrier gives the existing realization between its own start and end presents. -/
theorem carries_realizes {g : ℝ → V} {w : SegWord K} {a : ℝ} (h : Carries D π g a w) :
    Realizes D π (pieces a w) (g a) (g (endT a w)) :=
  wreal_realizes (carries_wreal h)

/-- **Gluing named witnesses through their actual junctions.**  The behaviour follows each witness up to
and including its cell's end, then the glued remainder (the existing `join`).  For the empty word it is the
constant supplied present. -/
def glueW : V → SegWord K → List (ℝ → V) → ℝ → V
  | _, (b, _) :: w, p :: ps => join p (glueW (p b) w ps) b
  | x, [], _ => fun _ => x
  | x, _ :: _, [] => fun _ => x

/-- **The glued behaviour is a carrier that keeps every witness.**  Named witnesses glue into ONE behaviour
which carries the word, starts at the supplied start, ends at the supplied end and agrees with each named
witness on that witness's own closed cell.  The junction equality used at each cut is the one `WReal`
threads (`p b` is where the next witness starts); nothing is refitted. -/
theorem wreal_glue : ∀ {w : SegWord K} {ps : List (ℝ → V)} {a : ℝ} {x y : V}, WReal D π a w ps x y →
    Carries D π (glueW x w ps) a w ∧ glueW x w ps a = x ∧ glueW x w ps (endT a w) = y ∧
      WAgree (glueW x w ps) a w ps
  | [], [], _, _, _, h => by
      obtain ⟨rfl, hx⟩ := h
      exact ⟨hx, rfl, rfl, trivial⟩
  | (b, q) :: w, p :: ps, a, x, y, h => by
      obtain ⟨hab, hp, hpa, hag, hR⟩ := h
      obtain ⟨hc, hgb, hgy, hwa⟩ := wreal_glue (w := w) (ps := ps) hR
      have hle : ∀ t, t ≤ b → join p (glueW (p b) w ps) b t = p t := fun t ht => join_le ht
      have hge : ∀ t, b ≤ t → join p (glueW (p b) w ps) b t = glueW (p b) w ps t :=
        fun t ht => join_ge hgb.symm ht
      refine ⟨⟨hab, D.L.ext (fun t _ h2 => (hle t h2).symm) hp, fun t h1 h2 => ?_,
        carries_congr (fun t ht => (hge t ht).symm) hc⟩, (hle a hab).trans hpa,
        (hge _ (carries_le_endT hc)).trans hgy,
        ⟨fun t _ h2 => hle t h2, wagree_congr hR (fun t ht => (hge t ht).symm) hwa⟩⟩
      show π (join p (glueW (p b) w ps) b t) = q t
      rw [hle t h2]
      exact hag t h1 h2
  | [], _ :: _, _, _, _, h => False.elim h
  | _ :: _, [], _, _, _, h => False.elim h

/-- An existing realization has a carrier with the same start and end presents. -/
theorem realizes_carrier {w : SegWord K} {a : ℝ} {x y : V} (h : Realizes D π (pieces a w) x y) :
    ∃ g : ℝ → V, Carries D π g a w ∧ g a = x ∧ g (endT a w) = y := by
  obtain ⟨ps, hps⟩ := realizes_wreal h
  obtain ⟨hc, hx, hy, -⟩ := wreal_glue hps
  exact ⟨_, hc, hx, hy⟩

/-- **Carriers and realizations have the same endpoint pairs.** -/
theorem carries_iff_realizes {w : SegWord K} {a : ℝ} {x y : V} :
    (∃ g : ℝ → V, Carries D π g a w ∧ g a = x ∧ g (endT a w) = y) ↔ Realizes D π (pieces a w) x y := by
  constructor
  · rintro ⟨g, hc, rfl, rfl⟩
    exact carries_realizes hc
  · exact realizes_carrier

/-- A realization of a word is an actual run over the word's span. -/
theorem word_run {w : SegWord K} {a : ℝ} {x y : V} (h : Realizes D π (pieces a w) x y) :
    Run D a (endT a w) x y :=
  realizes_run _ a _ x y (pieces_kchain w a) h

end Carrier

end

end ASIMath.Dynamics.TimeSubdivision
