import Cascade.Language.Table
import Cascade.Bracket

/-!
# Cascade.Language.Canonical — canonical queries of tables

A table with a finite support is described up to homomorphism by one positive existential sentence, its
**canonical query**: an interpretation satisfies the query exactly when the table maps
homomorphically into it (an adaptation of the canonical database of Chandra and Merlin, 1977, to
the semantics of this language).  The semantics differs from the textbook one in three ways that
the adaptation has to respect: domains are subsets of one carrier, per sort (an element may lie in
several or in none); names are partial; and relations may hold of elements outside every domain.

**Visibility.**  A sentence reaches an element only through a quantifier over a domain or through a
name.  An element is **reachable** when it lies in some domain or some name denotes it
(`Interp.Reachable`); an interpretation is **visible** when every element of every tuple is
reachable (`Interp.Visible`).  Every interpretation agrees on every sentence with its **visible
part** — the same domains and names, and only the tuples of reachable elements
(`Interp.sentence_visiblePart_iff`).  Hence a table with a tuple on an unreachable element agrees
with the empty table on **every** sentence, yet admits no homomorphism to it (`Ghost.sentence_iff`,
`Ghost.no_hom`): homomorphic equivalence is strictly finer than agreement on positive existential
sentences, and no sentence at all defines the homomorphism upset of that table
(`Ghost.no_defining_sentence`).

**The canonical query** (`Table.canon`).  Over a finite support (`Table.Support`: lists of the sorts,
symbols and names the table uses), the query quantifies one variable per element and domain it lies
in, records the membership of every element in **every** sort whose domain contains it
(`Formula.memSort`), every tuple, and every denotation; an element outside every domain is written
by one of its names (`Table.Support.term`).  For a visible table and a nonempty carrier,

  `sat J ∅ (T.canon S) ↔ Nonempty (Hom T.toInterp J)` (`Table.sat_canon_iff`).

The carrier hypothesis is needed: a homomorphism is a total map on elements, so nothing maps into
an interpretation over an empty type, while the canonical query of the empty table is true there
(`Table.canon_needs_inhabited`).  Visibility is needed exactly: the canonical query of a table that is
not visible holds nowhere, not even in the table itself (`Table.not_sat_canon_of_not_visible`,
`Table.sat_canon_self_iff`), so the canonical query defines the homomorphism upset of a supported
table iff the table is visible (`Table.canon_defines_iff`).

**Consequences.**
* A visible table maps into `J` iff `J` satisfies every positive existential sentence true in the
  table (`Table.hom_iff_posEx`); two visible tables are homomorphically equivalent iff they agree on
  positive existential sentences (`Table.homEquiv_iff_posEx`).
* **Finite-basis definability.**  The homomorphism upset of finitely many visible tables is defined
  by one positive existential sentence, over every nonempty carrier (`upset_defined`).  The general
  converse — that a sentence preserved by all homomorphisms is equivalent to a positive existential
  one (the homomorphism preservation theorem; in the finite, Rossman 2008) — is not proved here.
* **The converse of extremal decision**, with an asymmetry.  For a family of visible tables, finite or
  not, a visible table `T` decides "somewhere" for every positive existential sentence iff it is
  homomorphically equivalent to a greatest member (`tops_iff_posEx`): the proof uses the canonical
  query of `T` and, separately, that of each member.  The candidate must be a table: an infinite
  candidate can decide "somewhere" without mapping into any member (`Cascade.Language.Locality`).
  The "everywhere" half needs more.  A visible table `B` decides "everywhere" iff it is
  homomorphically equivalent to a least member whenever some positive existential sentence defines
  the homomorphism upset of the family (`bottoms_iff_posEx_of_upset`; the members need not be
  tables): the proof uses the canonical query of `B` and that sentence.  Two cases supply the
  sentence: a least member that is a visible supported table, whose canonical query defines the
  upset, for any family, finite or not (`bottoms_iff_posEx_of_least`); and a finite listed family of
  visible tables, by the **disjunction** of the canonical queries of its members
  (`bottoms_iff_posEx`), with no least member assumed.  The half fails for some infinite families:
  over the infinite family of one-element tables each naming its element by a different name, the
  anonymous one-element table maps into every member and decides "everywhere" for every positive
  existential sentence (a sentence true throughout the family is true in it, positive or not), yet no
  member maps into it, the family has no least member, and no positive existential sentence defines
  its upset (`NameFamily.forall_iff`, `NameFamily.sentence_of_forall`, `NameFamily.not_bottoms`,
  `NameFamily.no_least`, `NameFamily.upset_not_definable`).  The same failure occurs over one binary
  symbol and no names, for the odd cycles above one edge; the infinite family of finite directed
  paths, which has a least member, satisfies the half (`Cascade.Language.Locality`).
-/

namespace Cascade.Language

variable {σ : Signature} {E : Type}

/-! ## Reachable elements and the visible part -/

/-- An element is **reachable** in an interpretation when it lies in the domain of some sort or some
name denotes it. -/
def Interp.Reachable (I : Interp σ E) (e : E) : Prop := (∃ s, e ∈ I.dom s) ∨ ∃ c, I.const c = some e

/-- **Visibility**: every element of every tuple of every relation is reachable. -/
def Interp.Visible (I : Interp σ E) : Prop := ∀ r es, I.holds r es → ∀ e ∈ es, I.Reachable e

/-- **The visible part**: the same domains and names, and only the tuples of reachable elements. -/
def Interp.visiblePart (I : Interp σ E) : Interp σ E :=
  { I with holds := fun r es => I.holds r es ∧ ∀ e ∈ es, I.Reachable e }

namespace Interp
variable {I : Interp σ E}

theorem visiblePart_visible (I : Interp σ E) : I.visiblePart.Visible := fun _ _ h => h.2

/-- **Typed interpretations are visible**: if every tuple lies in the domains its symbol's arity
assigns, every element of every tuple lies in some domain. -/
theorem visible_of_typed
    (h : ∀ r es, I.holds r es → List.Forall₂ (fun e s => e ∈ I.dom s) es (σ.arity r)) :
    I.Visible := by
  intro r es hr
  have key : ∀ {es : List E} {ss : List σ.sort}, List.Forall₂ (fun e s => e ∈ I.dom s) es ss →
      ∀ e ∈ es, ∃ s, e ∈ I.dom s := by
    intro es ss hf
    induction hf with
    | nil => intro e he; cases he
    | cons h1 _ ih =>
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact ⟨_, h1⟩
      · exact ih e he
  exact fun e he => Or.inl (key (h r es hr) e he)

theorem visiblePart_eq_self (h : I.Visible) : I.visiblePart = I := by
  rcases I with ⟨d, c, hs⟩
  simp only [visiblePart, Interp.mk.injEq, true_and]
  funext r es
  exact propext ⟨fun h' => h'.1, fun h' => ⟨h', h r es h'⟩⟩

/-- The visible part maps into the interpretation by the identity. -/
def visiblePartHom (I : Interp σ E) : Hom I.visiblePart I where
  toFun e := e
  dom _ _ h := h
  const _ _ h := h
  holds _ es h := by simpa using h.1

theorem eval_reachable {ρ : Assign E} (hρ : ∀ x e, ρ x = some e → I.Reachable e) :
    ∀ {t : Term} {e : E}, t.eval I ρ = some e → I.Reachable e
  | .var x, e, h => hρ x e h
  | .const c, _, h => Or.inr ⟨c, h⟩

theorem evalList_reachable {ρ : Assign E} (hρ : ∀ x e, ρ x = some e → I.Reachable e)
    {ts : List Term} {es : List E} (h : Term.evalList I ρ ts = some es) : ∀ e ∈ es, I.Reachable e := by
  rw [evalList_eq_some_iff] at h
  induction h with
  | nil => intro e he; cases he
  | cons h1 _ ih =>
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact eval_reachable hρ h1
    · exact ih e he

theorem update_reachable {ρ : Assign E} (hρ : ∀ x e, ρ x = some e → I.Reachable e) {x : ℕ} {e₀ : E}
    (h₀ : I.Reachable e₀) : ∀ y e, Function.update ρ x (some e₀) y = some e → I.Reachable e := by
  intro y e h
  by_cases hy : y = x
  · subst hy; simp only [Function.update_self, Option.some.injEq] at h; exact h ▸ h₀
  · rw [Function.update_of_ne hy] at h; exact hρ y e h

/-- **Satisfaction sees only the visible part**, under any assignment of reachable elements. -/
theorem sat_visiblePart_iff (I : Interp σ E) : ∀ (φ : Formula σ) (ρ : Assign E),
    (∀ x e, ρ x = some e → I.Reachable e) → (sat I.visiblePart ρ φ ↔ sat I ρ φ)
  | .tt, _, _ | .ff, _, _ => Iff.rfl
  | .not φ, ρ, hρ => not_congr (sat_visiblePart_iff I φ ρ hρ)
  | .and φ ψ, ρ, hρ => and_congr (sat_visiblePart_iff I φ ρ hρ) (sat_visiblePart_iff I ψ ρ hρ)
  | .or φ ψ, ρ, hρ => or_congr (sat_visiblePart_iff I φ ρ hρ) (sat_visiblePart_iff I ψ ρ hρ)
  | .rel r ts, ρ, hρ => by
    show (∃ es, Term.evalList I.visiblePart ρ ts = some es ∧ (I.holds r es ∧ ∀ e ∈ es, I.Reachable e))
      ↔ ∃ es, Term.evalList I ρ ts = some es ∧ I.holds r es
    rw [evalList_congr (show I.visiblePart.const = I.const from rfl)]
    exact ⟨fun ⟨es, h1, h2, _⟩ => ⟨es, h1, h2⟩,
      fun ⟨es, h1, h2⟩ => ⟨es, h1, h2, evalList_reachable hρ h1⟩⟩
  | .eq _ _, _, _ => Iff.rfl
  | .ex x s φ, ρ, hρ => exists_congr fun e => and_congr_right fun he =>
      sat_visiblePart_iff I φ _ (update_reachable hρ (Or.inl ⟨s, he⟩))
  | .all x s φ, ρ, hρ => forall_congr' fun e => imp_congr_right fun he =>
      sat_visiblePart_iff I φ _ (update_reachable hρ (Or.inl ⟨s, he⟩))

/-- **Every interpretation agrees with its visible part on every sentence.** -/
theorem sentence_visiblePart_iff (I : Interp σ E) (φ : Formula σ) :
    sat I.visiblePart Assign.empty φ ↔ sat I Assign.empty φ :=
  I.sat_visiblePart_iff φ _ fun _ _ h => by simp [Assign.empty] at h

/-- Interpretations with the same visible part agree on every sentence. -/
theorem sentence_iff_of_visiblePart_eq {J : Interp σ E} (h : I.visiblePart = J.visiblePart)
    (φ : Formula σ) : sat I Assign.empty φ ↔ sat J Assign.empty φ := by
  rw [← I.sentence_visiblePart_iff, h, J.sentence_visiblePart_iff]

end Interp

/-! ## The countermodel: a tuple nobody can see -/

namespace Ghost

/-- One sort and one unary symbol `R`. -/
def sig : Signature := ⟨Unit, Unit, fun _ => [()]⟩

/-- `R` holds of the element `0`, which lies in no domain and has no name. -/
def ghost : Table sig := ⟨fun _ => [], fun _ => none, fun _ => [[0]]⟩

/-- The empty table. -/
def empty : Table sig := ⟨fun _ => [], fun _ => none, fun _ => []⟩

theorem not_visible : ¬ ghost.toInterp.Visible := by
  intro h
  rcases h () [0] (List.mem_singleton.2 rfl) 0 (List.mem_singleton.2 rfl) with ⟨_, hs⟩ | ⟨_, hc⟩
  · exact List.not_mem_nil hs
  · simp [Table.toInterp, ghost] at hc

theorem visiblePart_eq : ghost.toInterp.visiblePart = empty.toInterp.visiblePart := by
  simp only [Interp.visiblePart, Table.toInterp, ghost, empty, Interp.mk.injEq, true_and]
  funext r es
  apply propext
  constructor
  · rintro ⟨h, hr⟩
    rw [List.mem_singleton] at h
    subst h
    rcases hr 0 (List.mem_singleton.2 rfl) with ⟨_, hs⟩ | ⟨_, hc⟩
    · exact absurd hs List.not_mem_nil
    · simp at hc
  · rintro ⟨h, -⟩; exact absurd h List.not_mem_nil

/-- **The ghost table agrees with the empty table on every sentence** … -/
theorem sentence_iff (φ : Formula sig) :
    sat ghost.toInterp Assign.empty φ ↔ sat empty.toInterp Assign.empty φ :=
  Interp.sentence_iff_of_visiblePart_eq visiblePart_eq φ

/-- … **yet admits no homomorphism to it.** -/
theorem no_hom : ¬ Nonempty (Hom ghost.toInterp empty.toInterp) := by
  rintro ⟨h⟩
  exact List.not_mem_nil (h.holds () [0] (List.mem_singleton.2 rfl))

/-- Homomorphic equivalence is strictly finer than agreement on sentences. -/
theorem not_homEquiv : ¬ HomEquiv ghost.toInterp empty.toInterp := fun h => no_hom h.1

/-- **No sentence defines the homomorphism upset of the ghost table.** -/
theorem no_defining_sentence :
    ¬ ∃ φ : Formula sig, ∀ J : Interp sig ℕ, sat J Assign.empty φ ↔ Nonempty (Hom ghost.toInterp J) := by
  rintro ⟨φ, hφ⟩
  have h1 : sat ghost.toInterp Assign.empty φ := (hφ _).2 ⟨Hom.id _⟩
  exact no_hom ((hφ _).1 ((sentence_iff φ).1 h1))

end Ghost

/-! ## Satisfaction depends only on the names mentioned -/

/-- The names a term mentions. -/
def Term.names : Term → List ℕ
  | .var _ => []
  | .const c => [c]

/-- The names a formula mentions. -/
def Formula.names : Formula σ → List ℕ
  | .tt | .ff => []
  | .not φ => Formula.names φ
  | .and φ ψ | .or φ ψ => Formula.names φ ++ Formula.names ψ
  | .rel _ ts => ts.flatMap Term.names
  | .eq t u => t.names ++ u.names
  | .ex _ _ φ | .all _ _ φ => Formula.names φ

theorem Term.eval_congr_names {I J : Interp σ E} {ρ : Assign E} :
    ∀ {t : Term}, (∀ c ∈ t.names, I.const c = J.const c) → t.eval I ρ = t.eval J ρ
  | .var _, _ => rfl
  | .const c, h => h c (List.mem_singleton.2 rfl)

theorem Term.evalList_congr_names {I J : Interp σ E} {ρ : Assign E} :
    ∀ ts : List Term, (∀ c ∈ ts.flatMap Term.names, I.const c = J.const c) →
      Term.evalList I ρ ts = Term.evalList J ρ ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Term.evalList,
      Term.eval_congr_names (t := t) fun c hc => h c (List.mem_flatMap.2 ⟨t, List.mem_cons_self .., hc⟩),
      Term.evalList_congr_names ts fun c hc => by
        obtain ⟨t', ht', hc'⟩ := List.mem_flatMap.1 hc
        exact h c (List.mem_flatMap.2 ⟨t', List.mem_cons_of_mem _ ht', hc'⟩)]

/-- **Satisfaction depends only on the denotations of the names a formula mentions.** -/
theorem sat_congr_names {I J : Interp σ E} (hd : I.dom = J.dom) (hh : I.holds = J.holds) :
    ∀ (φ : Formula σ) (ρ : Assign E), (∀ c ∈ φ.names, I.const c = J.const c) →
      (sat I ρ φ ↔ sat J ρ φ)
  | .tt, _, _ | .ff, _, _ => Iff.rfl
  | .not φ, ρ, h => not_congr (sat_congr_names hd hh φ ρ h)
  | .and φ ψ, ρ, h => and_congr (sat_congr_names hd hh φ ρ fun c hc => h c (List.mem_append_left _ hc))
      (sat_congr_names hd hh ψ ρ fun c hc => h c (List.mem_append_right _ hc))
  | .or φ ψ, ρ, h => or_congr (sat_congr_names hd hh φ ρ fun c hc => h c (List.mem_append_left _ hc))
      (sat_congr_names hd hh ψ ρ fun c hc => h c (List.mem_append_right _ hc))
  | .rel r ts, ρ, h => by
    simp only [sat, Term.evalList_congr_names ts h, hh]
  | .eq t u, ρ, h => by
    simp only [sat, Term.eval_congr_names (t := t) fun c hc => h c (List.mem_append_left _ hc),
      Term.eval_congr_names (t := u) fun c hc => h c (List.mem_append_right _ hc)]
  | .ex x s φ, ρ, h => by
    simp only [sat, hd]
    exact exists_congr fun e => and_congr_right fun _ => sat_congr_names hd hh φ _ h
  | .all x s φ, ρ, h => by
    simp only [sat, hd]
    exact forall_congr' fun e => imp_congr_right fun _ => sat_congr_names hd hh φ _ h

/-- Every formula leaves some name unmentioned. -/
theorem Formula.exists_fresh_name (φ : Formula σ) : ∃ n, n ∉ φ.names := by
  have : ∀ l : List ℕ, ∃ n, ∀ c ∈ l, c < n := by
    intro l
    induction l with
    | nil => exact ⟨0, fun _ h => absurd h List.not_mem_nil⟩
    | cons a l ih =>
      obtain ⟨n, hn⟩ := ih
      refine ⟨max (a + 1) n, fun c hc => ?_⟩
      rcases List.mem_cons.1 hc with rfl | hc
      · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self c) (Nat.le_max_left _ _)
      · exact Nat.lt_of_lt_of_le (hn c hc) (Nat.le_max_right _ _)
  obtain ⟨n, hn⟩ := this φ.names
  exact ⟨n, fun h => Nat.lt_irrefl n (hn n h)⟩

/-! ## Finite conjunctions, disjunctions and existential prefixes -/

/-- The conjunction of a list of formulas. -/
def Formula.conj : List (Formula σ) → Formula σ
  | [] => .tt
  | φ :: l => .and φ (Formula.conj l)

/-- The disjunction of a list of formulas. -/
def Formula.disj : List (Formula σ) → Formula σ
  | [] => .ff
  | φ :: l => .or φ (Formula.disj l)

/-- Existential quantification over a list of (variable, sort) pairs, outermost first. -/
def Formula.exs : List (ℕ × σ.sort) → Formula σ → Formula σ
  | [], φ => φ
  | p :: l, φ => .ex p.1 p.2 (Formula.exs l φ)

/-- "The value of the variable `x` lies in the domain of `s`." -/
def Formula.memSort (x : ℕ) (s : σ.sort) : Formula σ := .ex (x + 1) s (.eq (.var (x + 1)) (.var x))

section Connectives
variable {J : Interp σ E} {ρ : Assign E}

theorem sat_conj : ∀ l : List (Formula σ), sat J ρ (Formula.conj l) ↔ ∀ φ ∈ l, sat J ρ φ
  | [] => by simp [Formula.conj, sat]
  | φ :: l => by simp [Formula.conj, sat, sat_conj l]

theorem sat_disj : ∀ l : List (Formula σ), sat J ρ (Formula.disj l) ↔ ∃ φ ∈ l, sat J ρ φ
  | [] => by simp [Formula.disj, sat]
  | φ :: l => by simp [Formula.disj, sat, sat_disj l]

theorem conj_posEx : ∀ l : List (Formula σ), (∀ φ ∈ l, φ.PosEx) → (Formula.conj l).PosEx
  | [], _ => trivial
  | φ :: l, h => ⟨h φ (List.mem_cons_self ..), conj_posEx l fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ)⟩

theorem disj_posEx : ∀ l : List (Formula σ), (∀ φ ∈ l, φ.PosEx) → (Formula.disj l).PosEx
  | [], _ => trivial
  | φ :: l, h => ⟨h φ (List.mem_cons_self ..), disj_posEx l fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ)⟩

theorem exs_posEx {φ : Formula σ} (hφ : φ.PosEx) : ∀ Q : List (ℕ × σ.sort), (Formula.exs Q φ).PosEx
  | [] => hφ
  | _ :: Q => exs_posEx hφ Q

theorem memSort_posEx (x : ℕ) (s : σ.sort) : (Formula.memSort x s).PosEx := trivial

theorem sat_memSort {x : ℕ} {s : σ.sort} :
    sat J ρ (Formula.memSort x s) ↔ ∃ v, ρ x = some v ∧ v ∈ J.dom s := by
  have hx : x ≠ x + 1 := Nat.ne_of_lt (Nat.lt_succ_self x)
  simp only [Formula.memSort, sat, Term.eval, Function.update_self, Option.some.injEq,
    Function.update_of_ne hx]
  constructor
  · rintro ⟨e, he, w, rfl, hw⟩; exact ⟨e, hw, he⟩
  · rintro ⟨v, hv, hd⟩; exact ⟨v, hd, v, rfl, hv⟩

/-- A satisfied existential prefix has a satisfying assignment for its matrix. -/
theorem exists_of_sat_exs {φ : Formula σ} :
    ∀ (Q : List (ℕ × σ.sort)) (ρ : Assign E), sat J ρ (Formula.exs Q φ) → ∃ ρ', sat J ρ' φ
  | [], ρ, h => ⟨ρ, h⟩
  | _ :: Q, _, ⟨_, _, h⟩ => exists_of_sat_exs Q _ h

/-- A satisfied existential prefix has a satisfying assignment for its matrix that agrees with the
outer assignment on every variable the prefix does not bind. -/
theorem exists_agree_of_sat_exs {φ : Formula σ} :
    ∀ (Q : List (ℕ × σ.sort)) (ρ : Assign E), sat J ρ (Formula.exs Q φ) →
      ∃ ρ', (∀ x, x ∉ Q.map Prod.fst → ρ' x = ρ x) ∧ sat J ρ' φ
  | [], ρ, h => ⟨ρ, fun _ _ => rfl, h⟩
  | (y, _) :: Q, ρ, ⟨_, _, h⟩ => by
    obtain ⟨ρ', h1, h2⟩ := exists_agree_of_sat_exs Q _ h
    refine ⟨ρ', fun x hx => ?_, h2⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hx
    rw [h1 x hx.2, Function.update_of_ne hx.1]

/-- Every term of a list whose values exist has a value. -/
theorem eval_of_evalList {ρ : Assign E} {ts : List Term} {vs : List E}
    (h : Term.evalList J ρ ts = some vs) {t : Term} (ht : t ∈ ts) : ∃ v, t.eval J ρ = some v := by
  rw [evalList_eq_some_iff] at h
  revert ht
  induction h with
  | nil => intro ht; cases ht
  | cons h1 _ ih =>
    intro ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ⟨_, h1⟩
    · exact ih ht

/-- An existential prefix is satisfied by values in the domains of its sorts. -/
theorem sat_exs_of {φ : Formula σ} (g : ℕ → E) :
    ∀ (Q : List (ℕ × σ.sort)) (ρ : Assign E), (∀ p ∈ Q, g p.1 ∈ J.dom p.2) →
      sat J (fun x => if x ∈ Q.map Prod.fst then some (g x) else ρ x) φ → sat J ρ (Formula.exs Q φ)
  | [], ρ, _, h => by
    simp only [List.map_nil, List.not_mem_nil, ite_false] at h
    exact h
  | (x, s) :: Q, ρ, hQ, h => by
    refine ⟨g x, hQ (x, s) (List.mem_cons_self ..), sat_exs_of g Q _
      (fun p hp => hQ p (List.mem_cons_of_mem _ hp)) ?_⟩
    convert h using 2 with y
    by_cases hy : y ∈ Q.map Prod.fst
    · simp [hy]
    · by_cases hyx : y = x
      · subst hyx; simp
      · simp [hy, hyx]

end Connectives

/-! ## Supports and canonical queries of tables -/

namespace Table

/-- **A finite support** of a table: lists of sorts, relation symbols and names that cover every
domain, extent and denotation of the table. -/
structure Support (T : Table σ) where
  sorts : List σ.sort
  rels : List σ.rel
  names : List ℕ
  sorts_cover : ∀ s e, e ∈ T.dom s → s ∈ sorts
  rels_cover : ∀ r es, es ∈ T.holds r → r ∈ rels
  names_cover : ∀ c e, T.const c = some e → c ∈ names

/-- A table is **supported** when it has a finite support. -/
def Supported (T : Table σ) : Prop := Nonempty T.Support

variable {T : Table σ}

namespace Support
variable (S : T.Support)

/-- The memberships of the table: each element paired with each sort whose domain contains it. -/
def members : List (ℕ × σ.sort) := S.sorts.flatMap fun s => (T.dom s).map fun e => (e, s)

/-- Whether an element lies in some domain of the table. -/
def inDom (e : ℕ) : Bool := S.sorts.any fun s => (T.dom s).contains e

/-- A name of an element, if it has one. -/
def nameOf (e : ℕ) : Option ℕ := S.names.find? fun c => T.const c == some e

/-- The term standing for an element in the canonical query: its variable if it lies in a domain,
otherwise one of its names. -/
def term (e : ℕ) : Term :=
  if S.inDom e then .var e else
    match S.nameOf e with
    | some c => .const c
    | none => .var e

/-- The atoms of the canonical query: memberships, tuples and denotations. -/
def atoms : List (Formula σ) :=
  S.members.map (fun p => Formula.memSort p.1 p.2) ++
    (S.rels.flatMap fun r => (T.holds r).map fun es => .rel r (es.map S.term)) ++
    (S.names.filterMap fun c => (T.const c).map fun e => .eq (.const c) (S.term e))

theorem mem_members {e : ℕ} {s : σ.sort} : (e, s) ∈ S.members ↔ s ∈ S.sorts ∧ e ∈ T.dom s := by
  simp only [members, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨s', hs', e', he', rfl, rfl⟩; exact ⟨hs', he'⟩
  · rintro ⟨hs, he⟩; exact ⟨s, hs, e, he, rfl, rfl⟩

theorem inDom_iff {e : ℕ} : S.inDom e = true ↔ ∃ s, e ∈ T.dom s := by
  simp only [inDom, List.any_eq_true, List.contains_iff_mem]
  exact ⟨fun ⟨s, _, h⟩ => ⟨s, h⟩, fun ⟨s, h⟩ => ⟨s, S.sorts_cover s e h, h⟩⟩

theorem nameOf_spec {e c : ℕ} (h : S.nameOf e = some c) : c ∈ S.names ∧ T.const c = some e :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem nameOf_isSome {e c : ℕ} (h : T.const c = some e) : ∃ c', S.nameOf e = some c' := by
  have : (S.nameOf e).isSome = true :=
    List.find?_isSome.2 ⟨c, S.names_cover c e h, by simp [h]⟩
  exact Option.isSome_iff_exists.1 this

theorem mem_atoms_memSort {e : ℕ} {s : σ.sort} (h : e ∈ T.dom s) :
    Formula.memSort e s ∈ S.atoms :=
  List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.2 ⟨(e, s), S.mem_members.2 ⟨S.sorts_cover s e h, h⟩, rfl⟩))

theorem mem_atoms_rel {r : σ.rel} {es : List ℕ} (h : es ∈ T.holds r) :
    (Formula.rel r (es.map S.term) : Formula σ) ∈ S.atoms :=
  List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.2 ⟨r, S.rels_cover r es h, List.mem_map.2 ⟨es, h, rfl⟩⟩))

theorem mem_atoms_eq {c e : ℕ} (h : T.const c = some e) :
    (Formula.eq (.const c) (S.term e) : Formula σ) ∈ S.atoms :=
  List.mem_append_right _ (List.mem_filterMap.2 ⟨c, S.names_cover c e h, by simp [h]⟩)

theorem mem_atoms {a : Formula σ} : a ∈ S.atoms ↔
    (∃ e s, e ∈ T.dom s ∧ a = Formula.memSort e s) ∨
    (∃ r es, es ∈ T.holds r ∧ a = .rel r (es.map S.term)) ∨
    (∃ c e, T.const c = some e ∧ a = .eq (.const c) (S.term e)) := by
  constructor
  · intro h
    simp only [atoms, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_filterMap,
      Option.map_eq_some_iff] at h
    rcases h with (⟨⟨e, s⟩, hp, rfl⟩ | ⟨r, -, es, hes, rfl⟩) | ⟨c, -, e, hc, rfl⟩
    · exact Or.inl ⟨e, s, (S.mem_members.1 hp).2, rfl⟩
    · exact Or.inr (Or.inl ⟨r, es, hes, rfl⟩)
    · exact Or.inr (Or.inr ⟨c, e, hc, rfl⟩)
  · rintro (⟨e, s, h, rfl⟩ | ⟨r, es, h, rfl⟩ | ⟨c, e, h, rfl⟩)
    · exact S.mem_atoms_memSort h
    · exact S.mem_atoms_rel h
    · exact S.mem_atoms_eq h

theorem atoms_posEx : ∀ a ∈ S.atoms, a.PosEx := by
  intro a ha
  rcases S.mem_atoms.1 ha with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> trivial

/-- Term values of a list of elements. -/
theorem evalList_map {J : Interp σ E} {ρ : Assign E} {g : ℕ → E} :
    ∀ es : List ℕ, (∀ e ∈ es, (S.term e).eval J ρ = some (g e)) →
      Term.evalList J ρ (es.map S.term) = some (es.map g)
  | [], _ => rfl
  | e :: es, h => by
    simp only [List.map_cons, Term.evalList, h e (List.mem_cons_self ..),
      evalList_map es fun e' he' => h e' (List.mem_cons_of_mem _ he')]

end Support

/-- **The canonical query** of a table over a finite support. -/
def canon (T : Table σ) (S : T.Support) : Formula σ := Formula.exs S.members (Formula.conj S.atoms)

/-- **The canonical query is positive existential.** -/
theorem canon_posEx (S : T.Support) : (T.canon S).PosEx :=
  exs_posEx (conj_posEx _ S.atoms_posEx) _

section Canonical
variable {J : Interp σ E}

open Classical in
/-- The map read off an assignment satisfying the atoms. -/
noncomputable def Support.readOff [Nonempty E] (S : T.Support) (J : Interp σ E) (ρ : Assign E)
    (e : ℕ) : E :=
  if S.inDom e then (ρ e).getD (Classical.arbitrary E) else
    match S.nameOf e with
    | some c => (J.const c).getD (Classical.arbitrary E)
    | none => Classical.arbitrary E

theorem Support.term_eval_readOff [Nonempty E] (S : T.Support) {ρ : Assign E}
    (h : ∀ a ∈ S.atoms, sat J ρ a) {e : ℕ} (he : T.toInterp.Reachable e) :
    (S.term e).eval J ρ = some (S.readOff J ρ e) := by
  by_cases hd : S.inDom e = true
  · obtain ⟨s, hs⟩ := S.inDom_iff.1 hd
    obtain ⟨v, hv, -⟩ := sat_memSort.1 (h _ (S.mem_atoms_memSort hs))
    simp only [Support.term, Support.readOff, hd, ↓reduceIte, Term.eval, hv, Option.getD_some]
  · have hc : ∃ c, T.const c = some e := by
      rcases he with ⟨s, hs⟩ | hc
      · exact absurd (S.inDom_iff.2 ⟨s, hs⟩) hd
      · exact hc
    obtain ⟨c₀, hc₀⟩ := hc
    obtain ⟨c, hcn⟩ := S.nameOf_isSome hc₀
    have hspec := S.nameOf_spec hcn
    have hat := h _ (S.mem_atoms_eq hspec.2)
    have hterm : S.term e = .const c := by simp [Support.term, hd, hcn]
    rw [hterm] at hat
    obtain ⟨w, hw, -⟩ := hat
    simp only [Term.eval] at hw
    simp only [Support.readOff, hd, hcn, hterm, Term.eval, hw, Option.getD_some, Bool.false_eq_true,
      ↓reduceIte]

/-- **From the atoms to a homomorphism.** -/
theorem Support.hom_of_atoms [Nonempty E] (S : T.Support) (hT : T.toInterp.Visible) {ρ : Assign E}
    (h : ∀ a ∈ S.atoms, sat J ρ a) : Nonempty (Hom T.toInterp J) := by
  refine ⟨{ toFun := S.readOff J ρ, dom := ?_, const := ?_, holds := ?_ }⟩
  · intro s e he
    have he' : e ∈ T.dom s := he
    obtain ⟨v, hv, hd⟩ := sat_memSort.1 (h _ (S.mem_atoms_memSort he'))
    have ht := S.term_eval_readOff h (Or.inl ⟨s, he'⟩)
    have hin : S.inDom e = true := S.inDom_iff.2 ⟨s, he'⟩
    simp only [Support.term, hin, ↓reduceIte, Term.eval, hv, Option.some.injEq] at ht
    exact ht ▸ hd
  · intro c e hc
    obtain ⟨w, hw, hw'⟩ := h _ (S.mem_atoms_eq hc)
    rw [S.term_eval_readOff h (Or.inr ⟨c, hc⟩), Option.some.injEq] at hw'
    exact hw'.symm ▸ hw
  · intro r es hes
    obtain ⟨vs, hvs, hJ⟩ := h _ (S.mem_atoms_rel hes)
    rw [S.evalList_map es fun e he => S.term_eval_readOff h (hT r es hes e he), Option.some.injEq]
      at hvs
    exact hvs ▸ hJ

/-- **From a homomorphism to the canonical query.** -/
theorem Support.sat_canon_of_hom (S : T.Support) (hT : T.toInterp.Visible)
    (f : Hom T.toInterp J) : sat J Assign.empty (T.canon S) := by
  classical
  let ρ : Assign E := fun x => if x ∈ S.members.map Prod.fst then some (f.toFun x) else Assign.empty x
  have hρ : ∀ e s, e ∈ T.dom s → ρ e = some (f.toFun e) := by
    intro e s h
    have : e ∈ S.members.map Prod.fst :=
      List.mem_map.2 ⟨(e, s), S.mem_members.2 ⟨S.sorts_cover s e h, h⟩, rfl⟩
    show (if e ∈ S.members.map Prod.fst then _ else _) = _
    simp only [this, ↓reduceIte]
  have hterm : ∀ e, T.toInterp.Reachable e → (S.term e).eval J ρ = some (f.toFun e) := by
    intro e he
    by_cases hd : S.inDom e = true
    · obtain ⟨s, hs⟩ := S.inDom_iff.1 hd
      simp only [Support.term, hd, ↓reduceIte, Term.eval]
      exact hρ e s hs
    · have hc : ∃ c, T.const c = some e := by
        rcases he with ⟨s, hs⟩ | hc
        · exact absurd (S.inDom_iff.2 ⟨s, hs⟩) hd
        · exact hc
      obtain ⟨c₀, hc₀⟩ := hc
      obtain ⟨c, hcn⟩ := S.nameOf_isSome hc₀
      have hterm : S.term e = .const c := by simp [Support.term, hd, hcn]
      rw [hterm]
      exact f.const c e (S.nameOf_spec hcn).2
  apply sat_exs_of f.toFun S.members Assign.empty
  · rintro ⟨e, s⟩ hp
    exact f.dom s e (S.mem_members.1 hp).2
  · rw [sat_conj]
    intro a ha
    rcases S.mem_atoms.1 ha with ⟨e, s, h, rfl⟩ | ⟨r, es, h, rfl⟩ | ⟨c, e, h, rfl⟩
    · exact sat_memSort.2 ⟨f.toFun e, hρ e s h, f.dom s e h⟩
    · exact ⟨es.map f.toFun, S.evalList_map es fun e he => hterm e (hT r es h e he), f.holds r es h⟩
    · exact ⟨f.toFun e, f.const c e h, hterm e (Or.inr ⟨c, h⟩)⟩

/-- **Canonical queries at the semantics of this language.**  For a visible table with a finite
support and an interpretation over a nonempty carrier, the interpretation satisfies the canonical
query iff the table maps homomorphically into it. -/
theorem sat_canon_iff [Nonempty E] (S : T.Support) (hT : T.toInterp.Visible) (J : Interp σ E) :
    sat J Assign.empty (T.canon S) ↔ Nonempty (Hom T.toInterp J) := by
  constructor
  · intro h
    obtain ⟨ρ, hρ⟩ := exists_of_sat_exs _ _ h
    exact S.hom_of_atoms hT ((sat_conj _).1 hρ)
  · rintro ⟨f⟩
    exact S.sat_canon_of_hom hT f

/-- A visible table satisfies its own canonical query. -/
theorem sat_canon_self (S : T.Support) (hT : T.toInterp.Visible) :
    sat T.toInterp Assign.empty (T.canon S) :=
  S.sat_canon_of_hom hT (Hom.id _)

end Canonical

/-- **The carrier must be inhabited**: the canonical query of the empty table is true in an
interpretation over the empty type, into which nothing maps. -/
theorem canon_needs_inhabited :
    ∃ (T : Table bareSig) (S : T.Support) (J : Interp bareSig Empty),
      sat J Assign.empty (T.canon S) ∧ ¬ Nonempty (Hom T.toInterp J) := by
  refine ⟨⟨fun _ => [], fun _ => none, fun r => r.elim⟩,
    ⟨[], [], [], fun _ _ h => absurd h List.not_mem_nil, fun r => r.elim,
      fun _ _ h => by simp at h⟩,
    ⟨fun _ => ∅, fun _ => none, fun r => r.elim⟩, trivial, fun ⟨f⟩ => (f.toFun 0).elim⟩

/-- **The canonical query of a table that is not visible holds nowhere**: a tuple with an
unreachable element contributes an atom in which that element is written by its variable, and the
quantifier prefix, which binds only elements lying in domains, leaves that variable unbound. -/
theorem not_sat_canon_of_not_visible (S : T.Support) (hT : ¬ T.toInterp.Visible)
    (J : Interp σ E) : ¬ sat J Assign.empty (T.canon S) := by
  intro h
  apply hT
  intro r es hes e he
  by_contra hne
  obtain ⟨ρ, hρ, hs⟩ := exists_agree_of_sat_exs S.members Assign.empty h
  obtain ⟨vs, hvs, -⟩ := (sat_conj _).1 hs _ (S.mem_atoms_rel hes)
  have hd : S.inDom e = false := by
    cases hb : S.inDom e
    · rfl
    · exact (hne (Or.inl (S.inDom_iff.1 hb))).elim
  have hn : S.nameOf e = none := by
    cases hc : S.nameOf e with
    | none => rfl
    | some c => exact (hne (Or.inr ⟨c, (S.nameOf_spec hc).2⟩)).elim
  have hterm : S.term e = .var e := by simp [Support.term, hd, hn]
  obtain ⟨v, hv⟩ := eval_of_evalList hvs (List.mem_map_of_mem he)
  have hfree : e ∉ S.members.map Prod.fst := by
    intro hm
    obtain ⟨⟨e', s⟩, hp, rfl⟩ := List.mem_map.1 hm
    exact hne (Or.inl ⟨s, (S.mem_members.1 hp).2⟩)
  rw [hterm] at hv
  simp only [Term.eval, hρ e hfree, Assign.empty, reduceCtorEq] at hv

/-- **A table satisfies its own canonical query iff it is visible.** -/
theorem sat_canon_self_iff (S : T.Support) :
    sat T.toInterp Assign.empty (T.canon S) ↔ T.toInterp.Visible :=
  ⟨fun h => Classical.byContradiction fun hv => not_sat_canon_of_not_visible S hv _ h,
    sat_canon_self S⟩

/-- **Visibility is exactly the hypothesis of `sat_canon_iff`**: the canonical query of a supported
table is satisfied by exactly the interpretations over `ℕ` into which the table maps iff the table is
visible.  Without visibility it fails already at the table itself, into which the identity maps. -/
theorem canon_defines_iff (S : T.Support) :
    (∀ J : Interp σ ℕ, sat J Assign.empty (T.canon S) ↔ Nonempty (Hom T.toInterp J)) ↔
      T.toInterp.Visible :=
  ⟨fun h => (sat_canon_self_iff S).1 ((h _).2 ⟨Hom.id _⟩), fun hT J => sat_canon_iff S hT J⟩

/-! ## Homomorphisms and positive existential sentences -/

/-- **A visible table maps into `J` iff `J` satisfies every positive existential sentence true in the
table.** -/
theorem hom_iff_posEx [Nonempty E] (S : T.Support) (hT : T.toInterp.Visible) (J : Interp σ E) :
    Nonempty (Hom T.toInterp J) ↔
      ∀ φ : Formula σ, φ.PosEx → sat T.toInterp Assign.empty φ → sat J Assign.empty φ :=
  ⟨fun ⟨f⟩ _ hφ hs => f.sentence_of_posEx hφ hs,
   fun h => (sat_canon_iff S hT J).1 (h _ (canon_posEx S) (sat_canon_self S hT))⟩

/-- **Two visible tables are homomorphically equivalent iff they agree on every positive existential
sentence.**  Without visibility the converse fails (`Ghost.not_homEquiv`). -/
theorem homEquiv_iff_posEx {T' : Table σ} (S : T.Support) (S' : T'.Support)
    (hT : T.toInterp.Visible) (hT' : T'.toInterp.Visible) :
    HomEquiv T.toInterp T'.toInterp ↔
      ∀ φ : Formula σ, φ.PosEx → (sat T.toInterp Assign.empty φ ↔ sat T'.toInterp Assign.empty φ) :=
  ⟨fun h _ hφ => posEx_sat_iff_of_homEquiv h hφ,
   fun h => ⟨(hom_iff_posEx S hT _).2 fun φ hφ => (h φ hφ).1,
     (hom_iff_posEx S' hT' _).2 fun φ hφ => (h φ hφ).2⟩⟩

open Classical in
/-- The canonical query of a supported table (over a support chosen once), `ff` otherwise. -/
noncomputable def canonOf (T : Table σ) : Formula σ :=
  if h : T.Supported then T.canon (Classical.choice h) else .ff

theorem canonOf_posEx (T : Table σ) : T.canonOf.PosEx := by
  unfold canonOf; split
  · exact canon_posEx _
  · trivial

theorem sat_canonOf_iff [Nonempty E] (hS : T.Supported) (hT : T.toInterp.Visible) (J : Interp σ E) :
    sat J Assign.empty T.canonOf ↔ Nonempty (Hom T.toInterp J) := by
  unfold canonOf
  simp only [hS, ↓reduceDIte]
  exact sat_canon_iff _ hT J

/-! ## When the homomorphism upset of a table is definable -/

namespace Support
variable (S : T.Support)

/-- Whether an element is reachable, computed over the support. -/
def reachableB (e : ℕ) : Bool := S.inDom e || (S.nameOf e).isSome

theorem reachableB_iff {e : ℕ} : S.reachableB e = true ↔ T.toInterp.Reachable e := by
  simp only [reachableB, Bool.or_eq_true, S.inDom_iff, Option.isSome_iff_exists]
  refine or_congr Iff.rfl ⟨fun ⟨c, hc⟩ => ⟨c, (S.nameOf_spec hc).2⟩, fun ⟨c, hc⟩ => S.nameOf_isSome hc⟩

/-- **The visible part of a table**, computed over a support: only the tuples of reachable
elements. -/
def visibleTable : Table σ :=
  { T with holds := fun r => (T.holds r).filter fun es => es.all S.reachableB }

theorem visibleTable_toInterp : S.visibleTable.toInterp = T.toInterp.visiblePart := by
  simp only [Table.toInterp, visibleTable, Interp.visiblePart, Interp.mk.injEq, true_and]
  funext r es
  apply propext
  simp only [List.mem_filter, List.all_eq_true, S.reachableB_iff]
  rfl

/-- The support of a table supports its visible part. -/
def visibleSupport : S.visibleTable.Support where
  sorts := S.sorts
  rels := S.rels
  names := S.names
  sorts_cover := S.sorts_cover
  rels_cover r es h := S.rels_cover r es (List.mem_filter.1 h).1
  names_cover := S.names_cover

theorem visibleTable_visible : S.visibleTable.toInterp.Visible := by
  rw [S.visibleTable_toInterp]; exact Interp.visiblePart_visible _

end Support

/-- If a table maps into its visible part, the canonical query of the visible part defines its
homomorphism upset over every nonempty carrier. -/
theorem sat_visibleCanon_iff [Nonempty E] (S : T.Support)
    (h : Nonempty (Hom T.toInterp T.toInterp.visiblePart)) (J : Interp σ E) :
    sat J Assign.empty (S.visibleTable.canon S.visibleSupport) ↔ Nonempty (Hom T.toInterp J) := by
  rw [sat_canon_iff S.visibleSupport S.visibleTable_visible J, S.visibleTable_toInterp]
  obtain ⟨g⟩ := h
  exact ⟨fun ⟨f⟩ => ⟨f.comp g⟩, fun ⟨f⟩ => ⟨f.comp T.toInterp.visiblePartHom⟩⟩

/-- **Exactly when the homomorphism upset of a supported table is definable.**  Some sentence — of any
form — defines the interpretations into which `T` maps iff `T` maps into its own visible part; then
the canonical query of the visible part, a positive existential sentence, defines it
(`sat_visibleCanon_iff`).  Visible tables qualify trivially; the ghost table does not
(`Ghost.no_defining_sentence`). -/
theorem definable_iff (S : T.Support) :
    (∃ φ : Formula σ, ∀ J : Interp σ ℕ, sat J Assign.empty φ ↔ Nonempty (Hom T.toInterp J)) ↔
      Nonempty (Hom T.toInterp T.toInterp.visiblePart) := by
  constructor
  · rintro ⟨φ, hφ⟩
    have h1 : sat T.toInterp Assign.empty φ := (hφ _).2 ⟨Hom.id _⟩
    exact (hφ _).1 ((T.toInterp.sentence_visiblePart_iff φ).2 h1)
  · intro h
    exact ⟨_, sat_visibleCanon_iff S h⟩

end Table

/-! ## Finite-basis definability -/

open Table

/-- **Finite-basis definability.**  The homomorphism upset of finitely many visible supported tables
is defined, over every nonempty carrier, by one positive existential sentence. -/
theorem upset_defined (ts : List (Table σ)) (hts : ∀ U ∈ ts, U.Supported ∧ U.toInterp.Visible) :
    ∃ φ : Formula σ, φ.PosEx ∧ ∀ (E : Type) [Nonempty E] (J : Interp σ E),
      sat J Assign.empty φ ↔ ∃ U ∈ ts, Nonempty (Hom U.toInterp J) := by
  refine ⟨Formula.disj (ts.map canonOf), disj_posEx _ fun φ hφ => ?_, fun E _ J => ?_⟩
  · obtain ⟨U, -, rfl⟩ := List.mem_map.1 hφ; exact canonOf_posEx U
  · rw [sat_disj]
    constructor
    · rintro ⟨φ, hφ, hs⟩
      obtain ⟨U, hU, rfl⟩ := List.mem_map.1 hφ
      exact ⟨U, hU, (sat_canonOf_iff (hts U hU).1 (hts U hU).2 J).1 hs⟩
    · rintro ⟨U, hU, hh⟩
      exact ⟨U.canonOf, List.mem_map.2 ⟨U, hU, rfl⟩,
        (sat_canonOf_iff (hts U hU).1 (hts U hU).2 J).2 hh⟩

/-! ## The converse of extremal decision -/

/-- **The top half of the converse, for any family of visible tables.**  A visible table `T` decides
"somewhere" for every positive existential sentence over `Γ` iff every member maps into `T` and `T`
maps into some member — iff `T` is homomorphically equivalent to a greatest member
(`tops_homLE_iff`).  The family may be infinite: the proof uses the canonical query of `T` and,
separately, the canonical query of each member.  `T` must be a table (`Ray.not_tops`). -/
theorem tops_iff_posEx {Γ : Set (Interp σ ℕ)}
    (hΓ : ∀ I ∈ Γ, ∃ U : Table σ, U.Supported ∧ U.toInterp.Visible ∧ I = U.toInterp)
    {T : Table σ} (S : T.Support) (hT : T.toInterp.Visible) :
    (∀ φ : Formula σ, φ.PosEx → ((∃ I ∈ Γ, sat I Assign.empty φ) ↔ sat T.toInterp Assign.empty φ)) ↔
      Cascade.Bracket.Tops HomLE Γ T.toInterp := by
  constructor
  · intro h
    refine ⟨fun I hI => ?_, ?_⟩
    · obtain ⟨U, ⟨SU⟩, hU, rfl⟩ := hΓ I hI
      exact (sat_canon_iff SU hU _).1 ((h _ (canon_posEx SU)).1 ⟨_, hI, sat_canon_self SU hU⟩)
    · obtain ⟨I, hI, hs⟩ := (h _ (canon_posEx S)).2 (sat_canon_self S hT)
      exact ⟨I, hI, (sat_canon_iff S hT I).1 hs⟩
  · intro ht φ hφ
    exact extremal_exists_iff ht hφ

/-- **The bottom half of the converse, for a family whose homomorphism upset is positive
existentially definable.**  Let some positive existential sentence `ψ` hold in exactly the
interpretations over `ℕ` into which some member of `Γ` maps.  Then a visible table `B` decides
"everywhere" for every positive existential sentence over `Γ` iff `B` maps into every member and some
member maps into `B` — iff `B` is homomorphically equivalent to a least member
(`bottoms_homLE_iff`).  The members need not be tables.  The proof uses the canonical query of `B`
and the sentence `ψ`: true in every member, hence in `B`, hence some member maps into `B`. -/
theorem bottoms_iff_posEx_of_upset {Γ : Set (Interp σ ℕ)} {ψ : Formula σ} (hψ : ψ.PosEx)
    (hdef : ∀ J : Interp σ ℕ, sat J Assign.empty ψ ↔ ∃ I ∈ Γ, HomLE I J)
    {B : Table σ} (S : B.Support) (hB : B.toInterp.Visible) :
    (∀ φ : Formula σ, φ.PosEx →
        ((∀ I ∈ Γ, sat I Assign.empty φ) ↔ sat B.toInterp Assign.empty φ)) ↔
      Cascade.Bracket.Bottoms HomLE Γ B.toInterp := by
  constructor
  · intro h
    refine ⟨fun I hI => ?_, ?_⟩
    · exact (sat_canon_iff S hB I).1 ((h _ (canon_posEx S)).2 (sat_canon_self S hB) I hI)
    · exact (hdef _).1 ((h ψ hψ).1 fun I hI => (hdef I).2 ⟨I, hI, HomLE.refl I⟩)
  · intro hb φ hφ
    exact extremal_forall_iff hb hφ

/-- **The bottom half of the converse, for any family with a least member that is a visible
supported table.**  The family may be infinite and its other members need not be tables: the
canonical query of the least member defines the homomorphism upset of the family. -/
theorem bottoms_iff_posEx_of_least {Γ : Set (Interp σ ℕ)} {L : Table σ} (SL : L.Support)
    (hL : L.toInterp.Visible) (hLmem : L.toInterp ∈ Γ) (hleast : ∀ I ∈ Γ, HomLE L.toInterp I)
    {B : Table σ} (S : B.Support) (hB : B.toInterp.Visible) :
    (∀ φ : Formula σ, φ.PosEx →
        ((∀ I ∈ Γ, sat I Assign.empty φ) ↔ sat B.toInterp Assign.empty φ)) ↔
      Cascade.Bracket.Bottoms HomLE Γ B.toInterp :=
  bottoms_iff_posEx_of_upset (canon_posEx SL) (fun J => by
    rw [sat_canon_iff SL hL J]
    exact ⟨fun h => ⟨_, hLmem, h⟩, fun ⟨I, hI, hIJ⟩ => HomLE.trans (hleast I hI) hIJ⟩) S hB

/-- **The bottom half of the converse, for a finite listed family of visible tables.**  A visible
table `B` decides "everywhere" for every positive existential sentence over the family iff `B` maps
into every member and some member maps into `B` — iff `B` is homomorphically equivalent to a least
member (`bottoms_homLE_iff`).  No least member is assumed: the finite **disjunction** of the
canonical queries of the admitted members defines the homomorphism upset of the family
(`upset_defined`), and `bottoms_iff_posEx_of_upset` applies.  For some infinite families the
statement fails (`NameFamily.not_bottoms`; over a finite vocabulary, `OddCycle.not_bottoms`). -/
theorem bottoms_iff_posEx (ts : List (Table σ)) (cs : List (Formula σ))
    (hts : ∀ U ∈ ts, U.Supported ∧ U.toInterp.Visible) {B : Table σ} (S : B.Support)
    (hB : B.toInterp.Visible) :
    (∀ φ : Formula σ, φ.PosEx →
        ((∀ I ∈ familyOf ts cs, sat I Assign.empty φ) ↔ sat B.toInterp Assign.empty φ)) ↔
      Cascade.Bracket.Bottoms HomLE (familyOf ts cs) B.toInterp := by
  obtain ⟨ψ, hψ, hdef⟩ := upset_defined (ts.filter fun U => U.admits cs)
    fun U hU => hts U (List.mem_filter.1 hU).1
  refine bottoms_iff_posEx_of_upset hψ (fun J => ?_) S hB
  rw [hdef ℕ J]
  constructor
  · rintro ⟨U, hU, h⟩
    obtain ⟨hU, hc⟩ := List.mem_filter.1 hU
    exact ⟨U.toInterp, ⟨U, hU, (U.admits_iff cs).1 hc, rfl⟩, h⟩
  · rintro ⟨_, ⟨U, hU, hc, rfl⟩, h⟩
    exact ⟨U, List.mem_filter.2 ⟨hU, (U.admits_iff cs).2 hc⟩, h⟩

/-- **The converse of extremal decision for finite listed families of visible tables**: `(B, T)`
decide every positive existential sentence over the family — "everywhere" at `B`, "somewhere" at `T`
— iff `B` is homomorphically equivalent to a least member and `T` to a greatest one. -/
theorem extremal_exact_iff (ts : List (Table σ)) (cs : List (Formula σ))
    (hts : ∀ U ∈ ts, U.Supported ∧ U.toInterp.Visible) {B T : Table σ} (SB : B.Support)
    (ST : T.Support) (hB : B.toInterp.Visible) (hT : T.toInterp.Visible) :
    (∀ φ : Formula σ, φ.PosEx →
        ((∀ I ∈ familyOf ts cs, sat I Assign.empty φ) ↔ sat B.toInterp Assign.empty φ) ∧
        ((∃ I ∈ familyOf ts cs, sat I Assign.empty φ) ↔ sat T.toInterp Assign.empty φ)) ↔
      Cascade.Bracket.Bottoms HomLE (familyOf ts cs) B.toInterp ∧
        Cascade.Bracket.Tops HomLE (familyOf ts cs) T.toInterp := by
  rw [← bottoms_iff_posEx ts cs hts SB hB,
    ← tops_iff_posEx (fun I hI => by
      obtain ⟨U, hU, -, rfl⟩ := hI; exact ⟨U, (hts U hU).1, (hts U hU).2, rfl⟩) ST hT]
  exact ⟨fun h => ⟨fun φ hφ => (h φ hφ).1, fun φ hφ => (h φ hφ).2⟩,
    fun h φ hφ => ⟨h.1 φ hφ, h.2 φ hφ⟩⟩

/-! ## Infinite families: a lower bound that decides "everywhere" and is equivalent to no member -/

namespace NameFamily

/-- The one-element table whose element is named `n`, and by no other name. -/
def named (n : ℕ) : Table bareSig := ⟨fun _ => [0], fun c => if c = n then some 0 else none, fun r => r.elim⟩

/-- The one-element table without names. -/
def anonymous : Table bareSig := ⟨fun _ => [0], fun _ => none, fun r => r.elim⟩

/-- The infinite family of all `named n`. -/
def family : Set (Interp bareSig ℕ) := {I | ∃ n, I = (named n).toInterp}

theorem named_visible (n : ℕ) : (named n).toInterp.Visible := fun r => r.elim

/-- A support of `named n`. -/
def namedSupport (n : ℕ) : (named n).Support where
  sorts := [()]
  rels := []
  names := [n]
  sorts_cover _ _ _ := List.mem_singleton.2 rfl
  rels_cover r := r.elim
  names_cover c e h := by
    by_cases hc : c = n
    · exact List.mem_singleton.2 hc
    · simp [named, hc] at h

theorem anonymous_visible : anonymous.toInterp.Visible := fun r => r.elim

/-- A support of the anonymous table. -/
def anonymousSupport : anonymous.Support where
  sorts := [()]
  rels := []
  names := []
  sorts_cover _ _ _ := List.mem_singleton.2 rfl
  rels_cover r := r.elim
  names_cover _ _ h := by simp [anonymous] at h

/-- The identity maps the anonymous table into `named n`. -/
def anonymousHom (n : ℕ) : Hom anonymous.toInterp (named n).toInterp where
  toFun e := e
  dom _ _ h := h
  const _ _ h := by simp [Table.toInterp, anonymous] at h
  holds r := r.elim

/-- The anonymous table maps into every member. -/
theorem anonymous_le : ∀ I ∈ family, HomLE anonymous.toInterp I := by
  rintro _ ⟨n, rfl⟩
  exact ⟨anonymousHom n⟩

/-- A sentence true in every member is true in the anonymous table: it leaves some name `n`
unmentioned, and `named n` and the anonymous table differ only at `n`. -/
theorem sentence_of_forall (φ : Formula bareSig) (h : ∀ I ∈ family, sat I Assign.empty φ) :
    sat anonymous.toInterp Assign.empty φ := by
  obtain ⟨n, hn⟩ := φ.exists_fresh_name
  refine (sat_congr_names (I := (named n).toInterp) (J := anonymous.toInterp) rfl rfl φ _
    fun c hc => ?_).1 (h _ ⟨n, rfl⟩)
  have hcn : c ≠ n := fun e => hn (e ▸ hc)
  simp [Table.toInterp, named, anonymous, hcn]

/-- **The anonymous table decides "everywhere" over the family for every positive existential
sentence** … -/
theorem forall_iff (φ : Formula bareSig) (hφ : φ.PosEx) :
    (∀ I ∈ family, sat I Assign.empty φ) ↔ sat anonymous.toInterp Assign.empty φ :=
  ⟨sentence_of_forall φ, fun h I hI => (anonymous_le I hI).some.sentence_of_posEx hφ h⟩

theorem named_not_le (n m : ℕ) (h : n ≠ m) : ¬ HomLE (named n).toInterp (named m).toInterp := by
  rintro ⟨f⟩
  have := f.const n 0 (by simp [Table.toInterp, named])
  simp [Table.toInterp, named, h] at this

/-- … **yet no member maps into it** … -/
theorem not_bottoms : ¬ Cascade.Bracket.Bottoms HomLE family anonymous.toInterp := by
  rintro ⟨-, _, ⟨n, rfl⟩, ⟨f⟩⟩
  have := f.const n 0 (by simp [Table.toInterp, named])
  simp [Table.toInterp, anonymous] at this

/-- … **and the family has no least member.** -/
theorem no_least : ¬ ∃ I ∈ family, ∀ J ∈ family, HomLE I J := by
  rintro ⟨_, ⟨n, rfl⟩, h⟩
  exact named_not_le n (n + 1) (Nat.ne_of_lt (Nat.lt_succ_self n)) (h _ ⟨n + 1, rfl⟩)

/-- **No positive existential sentence defines the homomorphism upset of the family**: otherwise
`bottoms_iff_posEx_of_upset` would make the anonymous table bottom it. -/
theorem upset_not_definable :
    ¬ ∃ ψ : Formula bareSig, ψ.PosEx ∧
      ∀ J : Interp bareSig ℕ, sat J Assign.empty ψ ↔ ∃ I ∈ family, HomLE I J := by
  rintro ⟨ψ, hψ, hdef⟩
  exact not_bottoms
    ((bottoms_iff_posEx_of_upset hψ hdef anonymousSupport anonymous_visible).1 forall_iff)

end NameFamily

end Cascade.Language
