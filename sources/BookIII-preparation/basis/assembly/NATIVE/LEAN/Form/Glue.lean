import Form.Ops
import Form.Assemble

/-!
# Form.Glue — assembling partial candidates along a declared interface, and answering the
glued candidate from local summaries of local extremal completions

`Form.Assemble` glues **complete** edge lists.  This module glues **presentations** — partial
candidates with unknown interiors, open or closed boundaries, unsettled existence and
referent-level evidence — and proves the bridge to the complete-graph construction:

* `glue P Q` concatenates the declarations of two pieces.  Nothing is renamed and no identity is
  inferred.  **Identity is the declared interface over one shared numbering**: the pieces' common
  names must be exactly the declared interface `I` (`GlueOK.shared`; a coincident name outside `I`
  is refused by the checker `glueB`).  Independently numbered pieces must therefore be renumbered
  before assembly; a correspondence map with a renaming proved answer-preserving is **not**
  provided.
* **The sealed-interior assembly scope** (`GlueOK`): both pieces well declared; interface
  referents are top-level points, settled and claimed closed in both pieces (justified closure);
  every other holder of each piece lies inside a referent claimed closed in that piece (**sealed,
  independent interiors**); and neither piece declares or observes a connection between two
  interface points.
  Under these premises no admissible connection joins one piece's sealed interior to the other's
  or to the exterior (`lic_glue_blocked`), and within one piece the glued candidate licenses
  exactly what the piece licenses (`lic_glue`).
* `ask_glue` — **the bridge**: for questions between declared settled points of a cut set `C ⊇ I`,
  the glued candidate's exact `ask` answer equals `askSumm` evaluated on four **local** summaries:
  the interface summaries (`Form.summ`) of each piece's top completion (`localTop`) and of each
  piece's part of the bottom completion (`botPart`).  These are exactly the complete-graph pieces
  consumed by `glue_exact`; the summaries are `Form.Assemble`'s.  `askSumm` also runs the
  presentation checks (`presOK`, `knownOK`, `resolved`) on the glued candidate, so the route
  searches are local but the admissibility checks are not.
* **Alternatives are not assembled.**  `ask` (and so `askSumm`) declines with `msgUnresolved` when the
  glued candidate is not resolved — e.g. a whole-level attachment whose sub-parts are unknown.  The
  glued candidate's alternatives are answered exactly by running `askAlts` on the glued presentation
  (`Form.GlueDemo` §6); a local construction of them (alternatives of the glue as pairs of the
  pieces' alternatives, tallied from per-pair summaries) is not proved here and is not provided.
* **Reuse.**  Unchanged local route summaries permit reusing **route work**: stored summaries
  answer the current glued candidate exactly when its current checks are run (`ask_glue_stored`;
  `askSumm` runs them).  A whole stored answer is reused only under a stronger, sufficient
  contract that adds **stable check outcomes** (`presOK && knownOK`, `resolved`) to the assembly,
  cut, endpoint, bound and summary conditions (`ask_glue_reuse`).  Unchanged summaries alone do not
  preserve a stored answer (an observation inside a sealed interior can empty the family,
  `Form.GlueDemo` §7).  The complete-graph theorem `Form.reuse_of_summary` is a separate result
  about edge lists.  The raw bottom part `botPart R base off` depends on the glued `base` (the
  maximum name over both pieces) and on the offset (the first piece's number of known
  connections).  The **sufficient** invalidation rule used here is: recompute a piece's stored
  bottom summary when the glued `base` or its offset changes.  The demo exhibits summaries that are unchanged under such a
  shift; invariance of `summ` under these renumberings is not proved, so the rule is conservative,
  not necessary.

Outside this scope (refused, not approximated): connections from a piece interior to the exterior
or to the other piece's interior, interface referents with interiors or open boundaries, gated or
correlated pieces, identity not declared on the interface, and local assembly of alternatives.
-/

namespace Form
namespace Pres

/-- **Assemble two pieces**: concatenate their declarations.  Identity is only what the pieces
already share by declared name; `GlueOK` requires those names to be exactly the interface. -/
def glue (P Q : Pres) : Pres where
  refs := P.refs ++ Q.refs
  parent := P.parent ++ Q.parent
  openI := P.openI ++ Q.openI
  closedB := P.closedB ++ Q.closedB
  unsettled := P.unsettled ++ Q.unsettled
  known := P.known ++ Q.known
  possible := P.possible ++ Q.possible
  excluded := P.excluded ++ Q.excluded

/-- The premises of the sealed-interior assembly scope (see the module header). -/
structure GlueOK (P Q : Pres) (I : List Nat) : Prop where
  wdP : P.wellDeclared = true
  wdQ : Q.wellDeclared = true
  shared : ∀ x, x ∈ P.refs → x ∈ Q.refs → x ∈ I
  ifP : ∀ x ∈ I, x ∈ P.refs ∧ P.isPoint x = true ∧ P.parentOf x = none ∧ x ∈ P.closedB ∧ x ∉ P.unsettled
  ifQ : ∀ x ∈ I, x ∈ Q.refs ∧ Q.isPoint x = true ∧ Q.parentOf x = none ∧ x ∈ Q.closedB ∧ x ∉ Q.unsettled
  sealP : ∀ h ∈ P.refs, P.isHolder h = true → h ∉ I → ∃ x ∈ P.ups h, x ∈ P.closedB
  sealQ : ∀ h ∈ Q.refs, Q.isHolder h = true → h ∉ I → ∃ x ∈ Q.ups h, x ∈ Q.closedB
  quietP : ∀ e ∈ P.known ++ P.possible ++ P.excluded, ¬ (e.1 ∈ I ∧ e.2 ∈ I)
  quietQ : ∀ e ∈ Q.known ++ Q.possible ++ Q.excluded, ¬ (e.1 ∈ I ∧ e.2 ∈ I)

section Basic
variable {P Q : Pres} {I : List Nat}

theorem parentOf_none_find {R : Pres} {x : Nat} (h : R.parentOf x = none) :
    R.parent.find? (fun p => p.1 == x) = none := by
  unfold parentOf at h; simpa using h

theorem parentOf_glue_P (g : GlueOK P Q I) {x : Nat} (hx : x ∈ P.refs) :
    (P.glue Q).parentOf x = P.parentOf x := by
  have hmQ := wellDeclared_mentions _ g.wdQ
  simp only [parentOf, glue, List.find?_append]
  cases hf : P.parent.find? (fun p => p.1 == x) with
  | some q => simp
  | none =>
    simp only [Option.none_or]
    by_cases hq : x ∈ Q.refs
    · have hI := g.shared x hx hq
      rw [parentOf_none_find (g.ifQ x hI).2.2.1]
    · rw [find_parent_none hmQ hq]

theorem parentOf_glue_Q (g : GlueOK P Q I) {x : Nat} (hx : x ∈ Q.refs) :
    (P.glue Q).parentOf x = Q.parentOf x := by
  have hmP := wellDeclared_mentions _ g.wdP
  simp only [parentOf, glue, List.find?_append]
  have : P.parent.find? (fun p => p.1 == x) = none := by
    by_cases hp : x ∈ P.refs
    · exact parentOf_none_find (g.ifP x (g.shared x hp hx)).2.2.1
    · exact find_parent_none hmP hp
  rw [this, Option.none_or]

theorem ups_sub_refs {R : Pres} (hs : R.struct = true) {o x : Nat} (ho : o ∈ R.refs)
    (hx : x ∈ R.ups o) : x ∈ R.refs := (R.struct_up hs ho hx).1

theorem termB_mono (R : Pres) : ∀ k o, R.termB k o = true → ∀ j, k ≤ j → R.termB j o = true
  | 0, o, h, j, _ => by
    simp only [termB, Option.isNone_iff_eq_none] at h
    cases j with
    | zero => simp [termB, h]
    | succ j => simp [termB, h]
  | k + 1, o, h, j, hj => by
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    simp only [termB] at h ⊢
    cases hp : R.parentOf o with
    | none => rfl
    | some w => simp only [hp] at h; exact termB_mono R k w h j (by omega)

/-- Containment of a referent of a piece is computed in the glued candidate as in the piece. -/
theorem ups_glue {R : Pres} (g : GlueOK P Q I) (hR : R = P ∨ R = Q) {o : Nat} (ho : o ∈ R.refs) :
    (P.glue Q).ups o = R.ups o := by
  have hwd : R.wellDeclared = true := by rcases hR with rfl | rfl; exact g.wdP; exact g.wdQ
  have hst := wellDeclared_struct _ hwd
  have hterm : R.termB R.refs.length o = true := by
    have := wellDeclared_term _ hwd; simp only [term, List.all_eq_true] at this; exact this o ho
  have hstab := R.upsF_stable _ o hterm
  have hlen : R.refs.length ≤ (P.glue Q).refs.length := by
    rcases hR with rfl | rfl <;> simp [glue]
  have hpar : ∀ x ∈ R.refs, (P.glue Q).parentOf x = R.parentOf x := by
    intro x hx; rcases hR with rfl | rfl
    · exact parentOf_glue_P g hx
    · exact parentOf_glue_Q g hx
  unfold ups
  rw [upsF_congr R _ _ _ ?_, hstab _ hlen]
  intro x hx
  rw [hstab _ hlen] at hx
  exact hpar x (ups_sub_refs hst ho hx)

theorem openI_glue {R : Pres} (g : GlueOK P Q I) (hR : R = P ∨ R = Q) {x : Nat} (hx : x ∈ R.refs) :
    x ∈ (P.glue Q).openI ↔ x ∈ R.openI := by
  have hmP := wellDeclared_mentions _ g.wdP
  have hmQ := wellDeclared_mentions _ g.wdQ
  simp only [glue, List.mem_append]
  rcases hR with rfl | rfl
  · constructor
    · rintro (h | h)
      · exact h
      · have hq := mentions_openI hmQ h
        have hpt := (g.ifQ x (g.shared x hx hq)).2.1
        simp [isPoint, h] at hpt
    · exact Or.inl
  · constructor
    · rintro (h | h)
      · have hp := mentions_openI hmP h
        have hpt := (g.ifP x (g.shared x hp hx)).2.1
        simp [isPoint, h] at hpt
      · exact h
    · exact Or.inr

theorem hasChild_glue {R : Pres} (g : GlueOK P Q I) (hR : R = P ∨ R = Q) {x : Nat} (hx : x ∈ R.refs) :
    (P.glue Q).hasChild x = R.hasChild x := by
  have hmP := wellDeclared_mentions _ g.wdP
  have hmQ := wellDeclared_mentions _ g.wdQ
  have hnP : ∀ y ∈ I, P.hasChild y = false := fun y hy => by
    have := (g.ifP y hy).2.1; simp only [isPoint, Bool.and_eq_true, Bool.not_eq_true'] at this
    exact this.2
  have hnQ : ∀ y ∈ I, Q.hasChild y = false := fun y hy => by
    have := (g.ifQ y hy).2.1; simp only [isPoint, Bool.and_eq_true, Bool.not_eq_true'] at this
    exact this.2
  have cP : P.hasChild x = true → x ∈ P.refs := fun h => by
    simp only [hasChild, List.any_eq_true, beq_iff_eq] at h
    obtain ⟨q, hq, rfl⟩ := h; exact (mentions_parent hmP hq).2
  have cQ : Q.hasChild x = true → x ∈ Q.refs := fun h => by
    simp only [hasChild, List.any_eq_true, beq_iff_eq] at h
    obtain ⟨q, hq, rfl⟩ := h; exact (mentions_parent hmQ hq).2
  have hsplit : (P.glue Q).hasChild x = (P.hasChild x || Q.hasChild x) := by
    simp [hasChild, glue, List.any_append]
  rw [hsplit]
  rcases hR with rfl | rfl
  · cases hq : Q.hasChild x
    · simp
    · have := hnQ x (g.shared x hx (cQ hq)); simp_all
  · cases hp : P.hasChild x
    · simp
    · have := hnP x (g.shared x (cP hp) hx); simp_all

theorem isHolder_glue {R : Pres} (g : GlueOK P Q I) (hR : R = P ∨ R = Q) {x : Nat} (hx : x ∈ R.refs) :
    (P.glue Q).isHolder x = R.isHolder x := by
  have hxg : x ∈ (P.glue Q).refs := by rcases hR with rfl | rfl <;> simp [glue, hx]
  unfold isHolder
  rw [hasChild_glue g hR hx]
  simp only [hxg, hx, decide_true, Bool.true_and]
  by_cases ho : x ∈ R.openI
  · simp [ho, (openI_glue g hR hx).2 ho]
  · have : x ∉ (P.glue Q).openI := fun h => ho ((openI_glue g hR hx).1 h)
    simp [ho, this]

theorem isPoint_glue {R : Pres} (g : GlueOK P Q I) (hR : R = P ∨ R = Q) {x : Nat} (hx : x ∈ R.refs) :
    (P.glue Q).isPoint x = R.isPoint x := by
  have hxg : x ∈ (P.glue Q).refs := by rcases hR with rfl | rfl <;> simp [glue, hx]
  unfold isPoint
  rw [hasChild_glue g hR hx]
  simp only [hxg, hx, decide_true, Bool.true_and]
  by_cases ho : x ∈ R.openI
  · simp [ho, (openI_glue g hR hx).2 ho]
  · have : x ∉ (P.glue Q).openI := fun h => ho ((openI_glue g hR hx).1 h)
    simp [ho, this]

/-- An interface point has no proper declared descendant in either piece. -/
theorem iface_bottom {R : Pres} (g : GlueOK P Q I) (hR : R = P ∨ R = Q) {o x : Nat}
    (ho : o ∈ R.refs) (hx : x ∈ R.ups o) (hI : x ∈ I) : o = x := by
  have hwd : R.wellDeclared = true := by rcases hR with rfl | rfl; exact g.wdP; exact g.wdQ
  have hpt : R.isPoint x = true := by rcases hR with rfl | rfl; exact (g.ifP x hI).2.1; exact (g.ifQ x hI).2.1
  exact R.point_bottom (wellDeclared_struct _ hwd) ho hx hpt

end Basic

/-! ## Licensing in the glued candidate -/

section Lic
variable {P Q : Pres} {I : List Nat}

/-- Owners of a piece, in the glued candidate. -/
def OwnIn (R : Pres) (oa : Option Nat) : Prop := ∀ o, oa = some o → o ∈ R.refs

theorem upsO_glue {R : Pres} (g : GlueOK P Q I) (hR : R = P ∨ R = Q) {oa : Option Nat}
    (h : OwnIn R oa) : (P.glue Q).upsO oa = R.upsO oa := by
  cases oa with
  | none => rfl
  | some o => simp [upsO, ups_glue g hR (h o rfl)]

theorem upsO_sub {R : Pres} (hs : R.struct = true) {oa : Option Nat} (h : OwnIn R oa) {x : Nat}
    (hx : x ∈ R.upsO oa) : x ∈ R.refs := by
  cases oa with
  | none => simp [upsO] at hx
  | some o => exact ups_sub_refs hs (h o rfl) hx

/-- **Within one piece, the glued candidate licenses exactly what the piece licenses.** -/
theorem lic_glue {R R' : Pres} (g : GlueOK P Q I)
    (hRR : (R = P ∧ R' = Q) ∨ (R = Q ∧ R' = P)) {oa oc : Option Nat}
    (ha : OwnIn R oa) (hc : OwnIn R oc) : (P.glue Q).lic oa oc = R.lic oa oc := by
  have hR : R = P ∨ R = Q := by rcases hRR with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  have hwd : R.wellDeclared = true := by rcases hR with rfl | rfl; exact g.wdP; exact g.wdQ
  have hwd' : R'.wellDeclared = true := by
    rcases hRR with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact g.wdQ; exact g.wdP
  have hs := wellDeclared_struct _ hwd
  have hm' := wellDeclared_mentions _ hwd'
  have hshare : ∀ x, x ∈ R.refs → x ∈ R'.refs → x ∈ I := by
    intro x h1 h2; rcases hRR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact g.shared x h1 h2
    · exact g.shared x h2 h1
  have hquiet' : ∀ e ∈ R'.known ++ R'.possible ++ R'.excluded, ¬ (e.1 ∈ I ∧ e.2 ∈ I) := by
    rcases hRR with ⟨_, rfl⟩ | ⟨_, rfl⟩; exact g.quietQ; exact g.quietP
  have hclosed : ∀ x ∈ I, x ∈ R.closedB := by
    intro x hx; rcases hR with rfl | rfl; exact (g.ifP x hx).2.2.2.1; exact (g.ifQ x hx).2.2.2.1
  -- the glued lists, split into the piece's and the other piece's
  have hlists : ((P.glue Q).excluded = R.excluded ++ R'.excluded ∨
      (P.glue Q).excluded = R'.excluded ++ R.excluded) ∧
      (∀ d, d ∈ (P.glue Q).possible ↔ d ∈ R.possible ∨ d ∈ R'.possible) ∧
      (∀ d, d ∈ (P.glue Q).excluded ↔ d ∈ R.excluded ∨ d ∈ R'.excluded) ∧
      (∀ x, x ∈ (P.glue Q).closedB ↔ x ∈ R.closedB ∨ x ∈ R'.closedB) := by
    rcases hRR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨Or.inl rfl, fun d => by simp [glue], fun d => by simp [glue], fun x => by simp [glue]⟩
    · exact ⟨Or.inr rfl, fun d => by simp [glue, or_comm], fun d => by simp [glue, or_comm],
        fun x => by simp [glue, or_comm]⟩
  obtain ⟨-, hpos, hexc, hcl⟩ := hlists
  rw [Bool.eq_iff_iff, lic_iff, lic_iff, upsO_glue g hR ha, upsO_glue g hR hc]
  have hupsd : ∀ d x, d ∈ R.refs → (x ∈ (P.glue Q).ups d ↔ x ∈ R.ups d) := fun d x hd => by
    rw [ups_glue g hR hd]
  have mentR : ∀ d ∈ R.possible, d.1 ∈ R.refs ∧ d.2 ∈ R.refs := fun d hd =>
    mentions_edge (wellDeclared_mentions _ hwd) (Or.inr (Or.inl hd))
  -- the other piece's declarations never apply inside this piece
  have otherD : ∀ d, (d ∈ R'.possible ∨ d ∈ R'.excluded) → d.1 ∈ R.upsO oa → d.2 ∈ R.upsO oc → False := by
    intro d hd h1 h2
    have r1 := upsO_sub hs ha h1
    have r2 := upsO_sub hs hc h2
    have m := mentions_edge hm' (by rcases hd with hd | hd; exact Or.inr (Or.inl hd); exact Or.inr (Or.inr hd))
    exact hquiet' d (by rcases hd with hd | hd <;> simp [hd]) ⟨hshare _ r1 m.1, hshare _ r2 m.2⟩
  constructor
  · rintro ⟨hx, hall⟩
    refine ⟨fun ⟨e, he, h1, h2⟩ => hx ⟨e, (hexc e).2 (Or.inl he), h1, h2⟩, fun x hxc => ?_⟩
    rcases hall x ((hcl x).2 (Or.inl hxc)) with hs' | ⟨d, hd, h1, h2, h3⟩
    · exact Or.inl hs'
    · rcases (hpos d).1 hd with hd | hd
      · have m := mentR d hd
        exact Or.inr ⟨d, hd, h1, h2, by rwa [hupsd _ _ m.1, hupsd _ _ m.2] at h3⟩
      · exact absurd (otherD d (Or.inl hd) h1 h2) id
  · rintro ⟨hx, hall⟩
    refine ⟨fun ⟨e, he, h1, h2⟩ => ?_, fun x hxc => ?_⟩
    · rcases (hexc e).1 he with he | he
      · exact hx ⟨e, he, h1, h2⟩
      · exact otherD e (Or.inr he) h1 h2
    · rcases (hcl x).1 hxc with hxc | hxc
      · rcases hall x hxc with hs' | ⟨d, hd, h1, h2, h3⟩
        · exact Or.inl hs'
        · have m := mentR d hd
          exact Or.inr ⟨d, (hpos d).2 (Or.inl hd), h1, h2, by rwa [hupsd _ _ m.1, hupsd _ _ m.2]⟩
      · -- a closure of the other piece: inside this piece only on the interface, closed here too
        by_cases hxR : x ∈ R.refs
        · have hxI := hshare x hxR (mentions_closedB hm' hxc)
          rcases hall x (hclosed x hxI) with hs' | ⟨d, hd, h1, h2, h3⟩
          · exact Or.inl hs'
          · have m := mentR d hd
            exact Or.inr ⟨d, (hpos d).2 (Or.inl hd), h1, h2, by rwa [hupsd _ _ m.1, hupsd _ _ m.2]⟩
        · left
          have n1 : x ∉ R.upsO oa := fun h => hxR (upsO_sub hs ha h)
          have n2 : x ∉ R.upsO oc := fun h => hxR (upsO_sub hs hc h)
          exact ⟨fun h => absurd h n1, fun h => absurd h n2⟩

/-- **Sealing**: a holder of one piece outside the interface is not licensed to connect with the
exterior or with the other piece's referents outside the interface, in either direction. -/
theorem lic_glue_blocked {R R' : Pres} (g : GlueOK P Q I)
    (hRR : (R = P ∧ R' = Q) ∨ (R = Q ∧ R' = P)) {h : Nat} (hh : h ∈ R.refs)
    (hH : R.isHolder h = true) (hI : h ∉ I) {oc : Option Nat}
    (hc : ∀ o, oc = some o → o ∈ R'.refs ∧ o ∉ I) :
    (P.glue Q).lic (some h) oc = false ∧ (P.glue Q).lic oc (some h) = false := by
  have hR : R = P ∨ R = Q := by rcases hRR with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  have hR' : R' = P ∨ R' = Q := by rcases hRR with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
  have hwd : R.wellDeclared = true := by rcases hR with rfl | rfl; exact g.wdP; exact g.wdQ
  have hwd' : R'.wellDeclared = true := by rcases hR' with rfl | rfl; exact g.wdP; exact g.wdQ
  have hs := wellDeclared_struct _ hwd
  have hs' := wellDeclared_struct _ hwd'
  have hm := wellDeclared_mentions _ hwd
  have hm' := wellDeclared_mentions _ hwd'
  have hshare : ∀ x, x ∈ R.refs → x ∈ R'.refs → x ∈ I := by
    intro x h1 h2; rcases hRR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact g.shared x h1 h2
    · exact g.shared x h2 h1
  obtain ⟨x, hxu, hxc⟩ : ∃ x ∈ R.ups h, x ∈ R.closedB := by
    rcases hRR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact g.sealP h hh hH hI
    · exact g.sealQ h hh hH hI
  have hxR : x ∈ R.refs := ups_sub_refs hs hh hxu
  have hxg : x ∈ (P.glue Q).closedB := by
    rcases hRR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [glue, hxc]
  have hupsh : (P.glue Q).ups h = R.ups h := ups_glue g hR hh
  -- the other owner's chain lies in the other piece, away from `R`'s non-interface referents
  have hocR : ∀ y, y ∈ (P.glue Q).upsO oc → y ∈ R.refs → False := by
    intro y hy hyR
    cases oc with
    | none => simp [upsO] at hy
    | some o =>
      obtain ⟨hoR', hoI⟩ := hc o rfl
      simp only [upsO, ups_glue g hR' hoR'] at hy
      have hyR' := ups_sub_refs hs' hoR' hy
      exact hoI (iface_bottom g hR' hoR' hy (hshare y hyR hyR') ▸ hshare y hyR hyR')
  have hcross : ¬ (x ∈ (P.glue Q).upsO (some h) ↔ x ∈ (P.glue Q).upsO oc) := by
    simp only [upsO, hupsh]
    exact fun hiff => hocR x (hiff.1 hxu) hxR
  have hpos : ∀ d, d ∈ (P.glue Q).possible ↔ d ∈ R.possible ∨ d ∈ R'.possible := by
    intro d; rcases hRR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [glue]
    · simp [glue, or_comm]
  -- no declaration joins the two sides
  have noAuth : ∀ d ∈ (P.glue Q).possible, (d.1 ∈ (P.glue Q).upsO (some h) ∧ d.2 ∈ (P.glue Q).upsO oc) ∨
      (d.1 ∈ (P.glue Q).upsO oc ∧ d.2 ∈ (P.glue Q).upsO (some h)) → False := by
    intro d hd hdd
    simp only [upsO, hupsh] at hdd
    rcases (hpos d).1 hd with hd | hd
    · have md := mentions_edge hm (Or.inr (Or.inl hd))
      rcases hdd with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact hocR _ h2 md.2
      · exact hocR _ h1 md.1
    · have md := mentions_edge hm' (Or.inr (Or.inl hd))
      rcases hdd with ⟨h1, _⟩ | ⟨_, h2⟩
      · have hyR := ups_sub_refs hs hh h1
        have hyI := hshare _ hyR md.1
        exact hI ((iface_bottom g hR hh h1 hyI) ▸ hyI)
      · have hyR := ups_sub_refs hs hh h2
        have hyI := hshare _ hyR md.2
        exact hI ((iface_bottom g hR hh h2 hyI) ▸ hyI)
  constructor
  · rw [Bool.eq_false_iff]
    intro hl
    rw [lic_iff] at hl
    rcases hl.2 x hxg with hs'' | ⟨d, hd, h1, h2, _⟩
    · exact hcross hs''
    · exact noAuth d hd (Or.inl ⟨h1, h2⟩)
  · rw [Bool.eq_false_iff]
    intro hl
    rw [lic_iff] at hl
    rcases hl.2 x hxg with hs'' | ⟨d, hd, h1, h2, _⟩
    · exact hcross hs''.symm
    · exact noAuth d hd (Or.inr ⟨h1, h2⟩)

/-- An interface point is not licensed to connect with the exterior. -/
theorem lic_glue_iface_ext (g : GlueOK P Q I) {p : Nat} (hp : p ∈ I) :
    (P.glue Q).lic (some p) none = false ∧ (P.glue Q).lic none (some p) = false := by
  have hpP := g.ifP p hp
  have hxg : p ∈ (P.glue Q).closedB := by simp [glue, hpP.2.2.2.1]
  have hself : p ∈ (P.glue Q).ups p := self_mem_ups _ p
  constructor
  · rw [Bool.eq_false_iff]; intro hl; rw [lic_iff] at hl
    rcases hl.2 p hxg with hs | ⟨d, _, _, h2, _⟩
    · exact absurd (hs.1 hself) (by simp [upsO])
    · simp [upsO] at h2
  · rw [Bool.eq_false_iff]; intro hl; rw [lic_iff] at hl
    rcases hl.2 p hxg with hs | ⟨d, _, h1, _, _⟩
    · exact absurd (hs.2 hself) (by simp [upsO])
    · simp [upsO] at h1

end Lic


/-! ## The glued candidate is well declared -/

section WD
variable {P Q : Pres} {I : List Nat}

theorem glue_mentions (g : GlueOK P Q I) : (P.glue Q).mentionsOK = true := by
  have hP := wellDeclared_mentions _ g.wdP
  have hQ := wellDeclared_mentions _ g.wdQ
  simp only [mentionsOK, glue, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.mem_append] at hP hQ ⊢
  obtain ⟨⟨⟨⟨p1, p2⟩, p3⟩, p4⟩, p5⟩ := hP
  obtain ⟨⟨⟨⟨q1, q2⟩, q3⟩, q4⟩, q5⟩ := hQ
  refine ⟨⟨⟨⟨fun q hq => ?_, fun x hx => ?_⟩, fun x hx => ?_⟩, fun x hx => ?_⟩, fun e he => ?_⟩
  · rcases hq with hq | hq
    · exact ⟨Or.inl (p1 q hq).1, Or.inl (p1 q hq).2⟩
    · exact ⟨Or.inr (q1 q hq).1, Or.inr (q1 q hq).2⟩
  · rcases hx with hx | hx; exact Or.inl (p2 x hx); exact Or.inr (q2 x hx)
  · rcases hx with hx | hx; exact Or.inl (p3 x hx); exact Or.inr (q3 x hx)
  · rcases hx with hx | hx; exact Or.inl (p4 x hx); exact Or.inr (q4 x hx)
  · rcases he with ((he | he) | (he | he)) | (he | he)
    · exact ⟨Or.inl (p5 e (by simp [he])).1, Or.inl (p5 e (by simp [he])).2⟩
    · exact ⟨Or.inr (q5 e (by simp [he])).1, Or.inr (q5 e (by simp [he])).2⟩
    · exact ⟨Or.inl (p5 e (by simp [he])).1, Or.inl (p5 e (by simp [he])).2⟩
    · exact ⟨Or.inr (q5 e (by simp [he])).1, Or.inr (q5 e (by simp [he])).2⟩
    · exact ⟨Or.inl (p5 e (by simp [he])).1, Or.inl (p5 e (by simp [he])).2⟩
    · exact ⟨Or.inr (q5 e (by simp [he])).1, Or.inr (q5 e (by simp [he])).2⟩

theorem glue_refs {R : Pres} (hR : R = P ∨ R = Q) {x : Nat} (hx : x ∈ R.refs) :
    x ∈ (P.glue Q).refs := by
  rcases hR with rfl | rfl <;> simp [glue, hx]

theorem glue_refs_cases {x : Nat} (hx : x ∈ (P.glue Q).refs) : x ∈ P.refs ∨ x ∈ Q.refs := by
  simpa [glue] using hx

theorem glue_struct (g : GlueOK P Q I) : (P.glue Q).struct = true := by
  unfold struct
  rw [List.all_eq_true]
  intro o ho
  rcases glue_refs_cases ho with hoR | hoR
  all_goals
    first
    | (have hR : P = P ∨ P = Q := Or.inl rfl
       have hs := wellDeclared_struct _ g.wdP
       have hsR := hs; unfold struct at hsR; rw [List.all_eq_true] at hsR
       have h1 := hsR o hoR
       rw [ups_glue g hR hoR]
       rw [List.all_eq_true] at h1 ⊢
       intro x hx
       have h2 := h1 x hx
       have hxR := ups_sub_refs hs hoR hx
       simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.any_eq_true,
         decide_eq_true_eq, beq_iff_eq] at h2 ⊢
       obtain ⟨⟨_, h4⟩, h5⟩ := h2
       refine ⟨⟨glue_refs hR hxR, fun y hy => ?_⟩, ?_⟩
       · rw [ups_glue g hR hxR] at hy; exact h4 y hy
       · rcases h5 with h5 | ⟨c, hc, hpc⟩
         · exact Or.inl h5
         · exact Or.inr ⟨c, hc, by rw [parentOf_glue_P g (ups_sub_refs hs hoR hc)]; exact hpc⟩)
    | (have hR : Q = P ∨ Q = Q := Or.inr rfl
       have hs := wellDeclared_struct _ g.wdQ
       have hsR := hs; unfold struct at hsR; rw [List.all_eq_true] at hsR
       have h1 := hsR o hoR
       rw [ups_glue g hR hoR]
       rw [List.all_eq_true] at h1 ⊢
       intro x hx
       have h2 := h1 x hx
       have hxR := ups_sub_refs hs hoR hx
       simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.any_eq_true,
         decide_eq_true_eq, beq_iff_eq] at h2 ⊢
       obtain ⟨⟨_, h4⟩, h5⟩ := h2
       refine ⟨⟨glue_refs hR hxR, fun y hy => ?_⟩, ?_⟩
       · rw [ups_glue g hR hxR] at hy; exact h4 y hy
       · rcases h5 with h5 | ⟨c, hc, hpc⟩
         · exact Or.inl h5
         · exact Or.inr ⟨c, hc, by rw [parentOf_glue_Q g (ups_sub_refs hs hoR hc)]; exact hpc⟩)

theorem termB_congr (R R' : Pres) (hs : R.struct = true) :
    ∀ k o, o ∈ R.refs → (∀ x ∈ R.refs, R'.parentOf x = R.parentOf x) →
      R'.termB k o = R.termB k o
  | 0, o, _, h => by simp [termB, h o ‹_›]
  | k + 1, o, ho, h => by
    simp only [termB, h o ho]
    cases hp : R.parentOf o with
    | none => rfl
    | some w =>
      have hn : 0 < R.refs.length := List.length_pos_of_mem ho
      have hw : w ∈ R.refs := ups_sub_refs hs ho (R.mem_ups_parent hn hp)
      exact termB_congr R R' hs k w hw h

theorem glue_term (g : GlueOK P Q I) : (P.glue Q).term = true := by
  unfold term
  rw [List.all_eq_true]
  intro o ho
  have key : ∀ R : Pres, (R = P ∨ R = Q) → o ∈ R.refs → (P.glue Q).termB (P.glue Q).refs.length o = true := by
    intro R hR hoR
    have hwd : R.wellDeclared = true := by rcases hR with rfl | rfl; exact g.wdP; exact g.wdQ
    have hs := wellDeclared_struct _ hwd
    have ht : R.termB R.refs.length o = true := by
      have := wellDeclared_term _ hwd; simp only [term, List.all_eq_true] at this; exact this o hoR
    have hlen : R.refs.length ≤ (P.glue Q).refs.length := by rcases hR with rfl | rfl <;> simp [glue]
    have hpar : ∀ x ∈ R.refs, (P.glue Q).parentOf x = R.parentOf x := by
      intro x hx; rcases hR with rfl | rfl
      · exact parentOf_glue_P g hx
      · exact parentOf_glue_Q g hx
    rw [termB_congr R (P.glue Q) hs _ o hoR hpar]
    exact termB_mono R _ o ht _ hlen
  rcases glue_refs_cases ho with h | h
  · exact key P (Or.inl rfl) h
  · exact key Q (Or.inr rfl) h

theorem glue_nodup (g : GlueOK P Q I) : ((P.glue Q).parent.map Prod.fst).Nodup := by
  have hP : (P.parent.map Prod.fst).Nodup := by
    have := g.wdP; simp only [wellDeclared, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.2
  have hQ : (Q.parent.map Prod.fst).Nodup := by
    have := g.wdQ; simp only [wellDeclared, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.2
  have hmP := wellDeclared_mentions _ g.wdP
  have hmQ := wellDeclared_mentions _ g.wdQ
  simp only [glue, List.map_append]
  refine List.nodup_append.2 ⟨hP, hQ, ?_⟩
  intro a ha b hb hab
  subst hab
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
  obtain ⟨q', hq', hqq⟩ := List.mem_map.1 hb
  have h1 := (mentions_parent hmP hq).1
  have h2 : q.1 ∈ Q.refs := hqq ▸ (mentions_parent hmQ hq').1
  have hI := g.shared _ h1 h2
  have hnone := parentOf_none_find (g.ifP _ hI).2.2.1
  rw [List.find?_eq_none] at hnone
  exact hnone q hq (by simp)

/-- **The glued candidate is well declared.** -/
theorem glue_wellDeclared (g : GlueOK P Q I) : (P.glue Q).wellDeclared = true := by
  simp only [wellDeclared, glue_mentions g, glue_struct g, glue_term g, Bool.and_self, Bool.true_and,
    decide_eq_true_eq]
  exact glue_nodup g

end WD

/-! ## The top of the glued candidate splits into the pieces' local tops -/

section Top
variable {P Q : Pres} {I : List Nat}

/-- A piece's top completion, restricted to connections between its holders. -/
def localTop (R : Pres) : List Edge :=
  R.topE.filter (fun e => decide (e.1 ∈ R.holders) && decide (e.2 ∈ R.holders))

theorem mem_localTop {R : Pres} {e : Edge} :
    e ∈ localTop R ↔ e.1 ∈ R.holders ∧ e.2 ∈ R.holders ∧ R.lic (some e.1) (some e.2) = true := by
  obtain ⟨a, c⟩ := e
  simp only [localTop, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, R.mem_topE]
  constructor
  · rintro ⟨⟨_, _, hl⟩, ha, hc⟩
    simp only [topOwner, ha, hc, if_true] at hl
    exact ⟨ha, hc, hl⟩
  · rintro ⟨ha, hc, hl⟩
    refine ⟨⟨List.mem_append_left _ ha, List.mem_append_left _ hc, ?_⟩, ha, hc⟩
    simp only [topOwner, ha, hc, if_true]; exact hl

theorem holders_sub {R : Pres} {h : Nat} (hh : h ∈ R.holders) : h ∈ R.refs ∧ R.isHolder h = true :=
  ⟨R.mem_refs_of_isHolder ((R.mem_holders).1 hh), (R.mem_holders).1 hh⟩

theorem mem_holders_glue (g : GlueOK P Q I) {h : Nat} :
    h ∈ (P.glue Q).holders ↔ h ∈ P.holders ∨ h ∈ Q.holders := by
  rw [mem_holders]
  constructor
  · intro hH
    rcases glue_refs_cases ((P.glue Q).mem_refs_of_isHolder hH) with hr | hr
    · exact Or.inl ((P.mem_holders).2 (by rw [← isHolder_glue g (Or.inl rfl) hr]; exact hH))
    · exact Or.inr ((Q.mem_holders).2 (by rw [← isHolder_glue g (Or.inr rfl) hr]; exact hH))
  · rintro (hh | hh)
    · rw [isHolder_glue g (Or.inl rfl) (holders_sub hh).1]; exact (holders_sub hh).2
    · rw [isHolder_glue g (Or.inr rfl) (holders_sub hh).1]; exact (holders_sub hh).2

theorem iface_holders (g : GlueOK P Q I) {x : Nat} (hx : x ∈ I) : x ∈ P.holders ∧ x ∈ Q.holders :=
  ⟨(P.mem_holders).2 (P.isHolder_of_isPoint (g.ifP x hx).2.1),
   (Q.mem_holders).2 (Q.isHolder_of_isPoint (g.ifQ x hx).2.1)⟩

/-- A top connection of the glued candidate from a holder stays among holders and inside one
piece. -/
theorem topE_glue_step (g : GlueOK P Q I) {a c : Nat} (ha : a ∈ (P.glue Q).holders)
    (he : (a, c) ∈ (P.glue Q).topE) :
    c ∈ (P.glue Q).holders ∧ ((a, c) ∈ localTop P ∨ (a, c) ∈ localTop Q) := by
  obtain ⟨-, hc, hl⟩ := ((P.glue Q).mem_topE).1 he
  simp only [topOwner, ha, if_true] at hl
  have blockedP : ∀ {h}, h ∈ P.holders → h ∉ I → ∀ oc : Option Nat,
      (∀ o, oc = some o → o ∈ Q.refs ∧ o ∉ I) → (P.glue Q).lic (some h) oc = false :=
    fun hh hI oc hoc => (lic_glue_blocked g (Or.inl ⟨rfl, rfl⟩) (holders_sub hh).1 (holders_sub hh).2 hI hoc).1
  have blockedQ : ∀ {h}, h ∈ Q.holders → h ∉ I → ∀ oc : Option Nat,
      (∀ o, oc = some o → o ∈ P.refs ∧ o ∉ I) → (P.glue Q).lic (some h) oc = false :=
    fun hh hI oc hoc => (lic_glue_blocked g (Or.inr ⟨rfl, rfl⟩) (holders_sub hh).1 (holders_sub hh).2 hI hoc).1
  by_cases hcH : c ∈ (P.glue Q).holders
  · simp only [topOwner, hcH, if_true] at hl
    refine ⟨hcH, ?_⟩
    rcases (mem_holders_glue g).1 ha with haP | haQ <;> rcases (mem_holders_glue g).1 hcH with hcP | hcQ
    · left
      rw [lic_glue g (Or.inl ⟨rfl, rfl⟩) (fun o h => by cases h; exact (holders_sub haP).1)
        (fun o h => by cases h; exact (holders_sub hcP).1)] at hl
      exact (mem_localTop).2 ⟨haP, hcP, hl⟩
    · by_cases haI : a ∈ I
      · right
        have haQ := (iface_holders g haI).2
        rw [lic_glue g (Or.inr ⟨rfl, rfl⟩) (fun o h => by cases h; exact (holders_sub haQ).1)
          (fun o h => by cases h; exact (holders_sub hcQ).1)] at hl
        exact (mem_localTop).2 ⟨haQ, hcQ, hl⟩
      · by_cases hcI : c ∈ I
        · left
          have hcP := (iface_holders g hcI).1
          rw [lic_glue g (Or.inl ⟨rfl, rfl⟩) (fun o h => by cases h; exact (holders_sub haP).1)
            (fun o h => by cases h; exact (holders_sub hcP).1)] at hl
          exact (mem_localTop).2 ⟨haP, hcP, hl⟩
        · exact absurd hl (by rw [blockedP haP haI (some c) (fun o h => by
            cases h; exact ⟨(holders_sub hcQ).1, hcI⟩)]; simp)
    · by_cases haI : a ∈ I
      · left
        have haP := (iface_holders g haI).1
        rw [lic_glue g (Or.inl ⟨rfl, rfl⟩) (fun o h => by cases h; exact (holders_sub haP).1)
          (fun o h => by cases h; exact (holders_sub hcP).1)] at hl
        exact (mem_localTop).2 ⟨haP, hcP, hl⟩
      · by_cases hcI : c ∈ I
        · right
          have hcQ := (iface_holders g hcI).2
          rw [lic_glue g (Or.inr ⟨rfl, rfl⟩) (fun o h => by cases h; exact (holders_sub haQ).1)
            (fun o h => by cases h; exact (holders_sub hcQ).1)] at hl
          exact (mem_localTop).2 ⟨haQ, hcQ, hl⟩
        · exact absurd hl (by rw [blockedQ haQ haI (some c) (fun o h => by
            cases h; exact ⟨(holders_sub hcP).1, hcI⟩)]; simp)
    · right
      rw [lic_glue g (Or.inr ⟨rfl, rfl⟩) (fun o h => by cases h; exact (holders_sub haQ).1)
        (fun o h => by cases h; exact (holders_sub hcQ).1)] at hl
      exact (mem_localTop).2 ⟨haQ, hcQ, hl⟩
  · exfalso
    simp only [topOwner, hcH, if_false] at hl
    rcases (mem_holders_glue g).1 ha with haP | haQ
    · by_cases haI : a ∈ I
      · rw [(lic_glue_iface_ext g haI).1] at hl; cases hl
      · rw [blockedP haP haI none (fun o h => by cases h)] at hl; cases hl
    · by_cases haI : a ∈ I
      · rw [(lic_glue_iface_ext g haI).1] at hl; cases hl
      · rw [blockedQ haQ haI none (fun o h => by cases h)] at hl; cases hl

theorem walk_top_glue (g : GlueOK P Q I) :
    ∀ {k a b : Nat}, Walk (P.glue Q).topE k a b → a ∈ (P.glue Q).holders →
      Walk (localTop P ++ localTop Q) k a b := by
  intro k a b w
  induction w with
  | nil a => intro _; exact .nil a
  | cons he _ ih =>
    intro ha
    obtain ⟨hm, hpq⟩ := topE_glue_step g ha he
    exact .cons (by rcases hpq with h | h; exact List.mem_append_left _ h; exact List.mem_append_right _ h)
      (ih hm)

theorem localTop_sub (g : GlueOK P Q I) {e : Edge} (he : e ∈ localTop P ++ localTop Q) :
    e ∈ (P.glue Q).topE := by
  rw [(P.glue Q).mem_topE]
  rcases List.mem_append.1 he with he | he
  · obtain ⟨h1, h2, hl⟩ := (mem_localTop).1 he
    have g1 := (mem_holders_glue g).2 (Or.inl h1)
    have g2 := (mem_holders_glue g).2 (Or.inl h2)
    refine ⟨List.mem_append_left _ g1, List.mem_append_left _ g2, ?_⟩
    simp only [topOwner, g1, g2, if_true]
    rw [lic_glue g (Or.inl ⟨rfl, rfl⟩) (fun o h => by cases h; exact (holders_sub h1).1)
      (fun o h => by cases h; exact (holders_sub h2).1)]
    exact hl
  · obtain ⟨h1, h2, hl⟩ := (mem_localTop).1 he
    have g1 := (mem_holders_glue g).2 (Or.inr h1)
    have g2 := (mem_holders_glue g).2 (Or.inr h2)
    refine ⟨List.mem_append_left _ g1, List.mem_append_left _ g2, ?_⟩
    simp only [topOwner, g1, g2, if_true]
    rw [lic_glue g (Or.inr ⟨rfl, rfl⟩) (fun o h => by cases h; exact (holders_sub h1).1)
      (fun o h => by cases h; exact (holders_sub h2).1)]
    exact hl

end Top

/-! ## Endpoints, the bottom split, separation, and the bridge -/

/-- The cut set: declared, settled points of the glued candidate, containing the interface.
Questions are asked between members of the cut set. -/
structure CutOK (P Q : Pres) (I C : List Nat) : Prop where
  iface : ∀ x ∈ I, x ∈ C
  pts : ∀ x ∈ C, (P.glue Q).isPoint x = true ∧ x ∉ (P.glue Q).unsettled

section Bridge
variable {P Q : Pres} {I C : List Nat}

theorem cut_refs (hc : CutOK P Q I C) {x : Nat} (hx : x ∈ C) : x ∈ (P.glue Q).refs :=
  (P.glue Q).mem_refs_of_isHolder ((P.glue Q).isHolder_of_isPoint (hc.pts x hx).1)

theorem mem_topSet_glue (g : GlueOK P Q I) (hc : CutOK P Q I C) {S : List Nat}
    (hS : ∀ x ∈ S, x ∈ C) {a : Nat} : a ∈ (P.glue Q).topSet S ↔ a ∈ S := by
  simp only [topSet, List.mem_filter, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨ha, x, hx, hxa⟩
    have haR := (P.glue Q).mem_refs_of_isHolder (((P.glue Q).mem_holders).1 ha)
    have := (P.glue Q).point_bottom (glue_struct g) haR hxa (hc.pts x (hS x hx)).1
    exact this ▸ hx
  · intro ha
    have hp := (hc.pts a (hS a ha)).1
    exact ⟨((P.glue Q).mem_holders).2 ((P.glue Q).isHolder_of_isPoint hp), a, ha, self_mem_ups _ a⟩

theorem mem_kE_refs {R : Pres} (hm : R.mentionsOK = true) {i : Nat} (hi : i < R.known.length) :
    (R.kE i).1 ∈ R.refs ∧ (R.kE i).2 ∈ R.refs :=
  mentions_edge hm (Or.inl (R.kE_mem hi))

theorem mem_botSet_glue (g : GlueOK P Q I) (hc : CutOK P Q I C) {S : List Nat}
    (hS : ∀ x ∈ S, x ∈ C) {a : Nat} : a ∈ (P.glue Q).botSet S ↔ a ∈ S := by
  have hs : (P.glue Q).struct = true := glue_struct g
  have hm : (P.glue Q).mentionsOK = true := glue_mentions g
  simp only [botSet, List.mem_filter, List.any_eq_true, (P.glue Q).denB_iff]
  constructor
  · rintro ⟨ha, x, hx, o, ho, hxo⟩
    have hpx := (hc.pts x (hS x hx)).1
    change (P.glue Q).botOwner a = some o at ho
    rcases ((P.glue Q).mem_botLeaves).1 ha with ⟨i, hi, rfl | rfl⟩ | ⟨h, hh, rfl⟩
    · rw [(P.glue Q).botOwner_src hi, Option.some.injEq] at ho; subst ho
      have := (P.glue Q).point_bottom hs (mem_kE_refs hm hi).1 hxo hpx
      simp only [srcLeaf, this, hpx, if_true]; exact hx
    · rw [(P.glue Q).botOwner_dst hi, Option.some.injEq] at ho; subst ho
      have := (P.glue Q).point_bottom hs (mem_kE_refs hm hi).2 hxo hpx
      simp only [dstLeaf, this, hpx, if_true]; exact hx
    · rw [(P.glue Q).botOwner_core hh, Option.some.injEq] at ho; subst ho
      have := (P.glue Q).point_bottom hs ((P.glue Q).mem_refs_of_isHolder (((P.glue Q).mem_coreHolders).1 hh).1) hxo hpx
      simp only [core, this, hpx, if_true]; exact hx
  · intro ha
    obtain ⟨hp, hu⟩ := hc.pts a (hS a ha)
    have hh : a ∈ (P.glue Q).coreHolders := ((P.glue Q).mem_coreHolders).2 ⟨(P.glue Q).isHolder_of_isPoint hp, hu⟩
    have hca : (P.glue Q).core a = a := by simp [core, hp]
    refine ⟨?_, a, ha, a, ?_, self_mem_ups _ a⟩
    · rw [← hca]; exact ((P.glue Q).mem_botLeaves).2 (Or.inr ⟨a, hh, rfl⟩)
    · have := (P.glue Q).botOwner_core hh; rw [hca] at this; exact this

/-- A piece's part of the bottom completion, numbered from base `b` at known-connection offset
`off` (the glued bottom numbers the first piece's known connections first). -/
def botPart (R : Pres) (b off : Nat) : List Edge :=
  (List.range R.known.length).map (fun j =>
    (if R.isPoint (R.kE j).1 then (R.kE j).1 else b + 2 * (off + j),
     if R.isPoint (R.kE j).2 then (R.kE j).2 else b + 2 * (off + j) + 1))

theorem kE_glue_lt {i : Nat} (hi : i < P.known.length) : (P.glue Q).kE i = P.kE i := by
  simp only [kE, glue, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem kE_glue_add (j : Nat) : (P.glue Q).kE (P.known.length + j) = Q.kE j := by
  simp only [kE, glue, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left]

theorem mem_botE_glue (g : GlueOK P Q I) {e : Edge} :
    e ∈ (P.glue Q).botE ↔
      e ∈ botPart P (P.glue Q).base 0 ∨ e ∈ botPart Q (P.glue Q).base P.known.length := by
  have hmP := wellDeclared_mentions _ g.wdP
  have hmQ := wellDeclared_mentions _ g.wdQ
  have hlen : (P.glue Q).known.length = P.known.length + Q.known.length := by simp [glue]
  simp only [botE, botPart, List.mem_map, List.mem_range, hlen]
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases him : i < P.known.length
    · left
      refine ⟨i, him, ?_⟩
      simp only [srcLeaf, dstLeaf, kE_glue_lt him, isPoint_glue g (Or.inl rfl) (mem_kE_refs hmP him).1,
        isPoint_glue g (Or.inl rfl) (mem_kE_refs hmP him).2, Nat.zero_add]
    · right
      obtain ⟨j, rfl⟩ : ∃ j, i = P.known.length + j := ⟨i - P.known.length, by omega⟩
      have hj : j < Q.known.length := by omega
      refine ⟨j, hj, ?_⟩
      simp only [srcLeaf, dstLeaf, kE_glue_add, isPoint_glue g (Or.inr rfl) (mem_kE_refs hmQ hj).1,
        isPoint_glue g (Or.inr rfl) (mem_kE_refs hmQ hj).2]
  · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
    · refine ⟨i, by omega, ?_⟩
      simp only [srcLeaf, dstLeaf, kE_glue_lt hi, isPoint_glue g (Or.inl rfl) (mem_kE_refs hmP hi).1,
        isPoint_glue g (Or.inl rfl) (mem_kE_refs hmP hi).2, Nat.zero_add]
    · refine ⟨P.known.length + j, by omega, ?_⟩
      simp only [srcLeaf, dstLeaf, kE_glue_add, isPoint_glue g (Or.inr rfl) (mem_kE_refs hmQ hj).1,
        isPoint_glue g (Or.inr rfl) (mem_kE_refs hmQ hj).2]

theorem occ_botPart {R : Pres} (hm : R.mentionsOK = true) {b off v : Nat} (h : Occ (botPart R b off) v) :
    v ∈ R.refs ∨ ∃ j < R.known.length, v = b + 2 * (off + j) ∨ v = b + 2 * (off + j) + 1 := by
  obtain ⟨e, he, hv⟩ := h
  simp only [botPart, List.mem_map, List.mem_range] at he
  obtain ⟨j, hj, rfl⟩ := he
  rcases hv with hv | hv <;> simp only at hv <;> split at hv
  · exact Or.inl (hv ▸ (mem_kE_refs hm hj).1)
  · exact Or.inr ⟨j, hj, Or.inl hv.symm⟩
  · exact Or.inl (hv ▸ (mem_kE_refs hm hj).2)
  · exact Or.inr ⟨j, hj, Or.inr hv.symm⟩

theorem sep_botPart (g : GlueOK P Q I) (hc : CutOK P Q I C) :
    Separated (botPart P (P.glue Q).base 0) (botPart Q (P.glue Q).base P.known.length) C := by
  intro v h1 h2
  have hb : ∀ x, x ∈ (P.glue Q).refs → x < (P.glue Q).base := fun x hx => by
    have := (P.glue Q).lt_hub hx; unfold base; omega
  rcases occ_botPart (wellDeclared_mentions _ g.wdP) h1 with hv1 | ⟨j, hj, hv1⟩ <;>
    rcases occ_botPart (wellDeclared_mentions _ g.wdQ) h2 with hv2 | ⟨j', hj', hv2⟩
  · exact hc.iface v (g.shared v hv1 hv2)
  · have := hb v (glue_refs (Or.inl rfl) hv1); omega
  · have := hb v (glue_refs (Or.inr rfl) hv2); omega
  · omega

theorem sep_localTop (g : GlueOK P Q I) (hc : CutOK P Q I C) : Separated (localTop P) (localTop Q) C := by
  rintro v ⟨e, he, hv⟩ ⟨e', he', hv'⟩
  obtain ⟨h1, h2, -⟩ := (mem_localTop).1 he
  obtain ⟨h1', h2', -⟩ := (mem_localTop).1 he'
  have hP : v ∈ P.refs := by rcases hv with rfl | rfl; exact (holders_sub h1).1; exact (holders_sub h2).1
  have hQ : v ∈ Q.refs := by rcases hv' with rfl | rfl; exact (holders_sub h1').1; exact (holders_sub h2').1
  exact hc.iface v (g.shared v hP hQ)

theorem route_top_glue (g : GlueOK P Q I) (hc : CutOK P Q I C) {S T : List Nat}
    (hS : ∀ x ∈ S, x ∈ C) (hT : ∀ x ∈ T, x ∈ C) (ℓ : Nat) :
    RouteP (P.glue Q).topE (· ∈ (P.glue Q).topSet S) (· ∈ (P.glue Q).topSet T) ℓ ↔
      RouteP (localTop P ++ localTop Q) (· ∈ S) (· ∈ T) ℓ := by
  constructor
  · rintro ⟨a, c, k, ha, hcT, h1, h2, w⟩
    have haH : a ∈ (P.glue Q).holders := (List.mem_filter.1 ha).1
    exact ⟨a, c, k, (mem_topSet_glue g hc hS).1 ha, (mem_topSet_glue g hc hT).1 hcT, h1, h2,
      walk_top_glue g w haH⟩
  · rintro ⟨a, c, k, ha, hcT, h1, h2, w⟩
    exact ⟨a, c, k, (mem_topSet_glue g hc hS).2 ha, (mem_topSet_glue g hc hT).2 hcT, h1, h2,
      w.mono (fun e he => localTop_sub g he)⟩

theorem route_bot_glue (g : GlueOK P Q I) (hc : CutOK P Q I C) {S T : List Nat}
    (hS : ∀ x ∈ S, x ∈ C) (hT : ∀ x ∈ T, x ∈ C) (ℓ : Nat) :
    RouteP (P.glue Q).botE (· ∈ (P.glue Q).botSet S) (· ∈ (P.glue Q).botSet T) ℓ ↔
      RouteP (botPart P (P.glue Q).base 0 ++ botPart Q (P.glue Q).base P.known.length) (· ∈ S) (· ∈ T) ℓ := by
  constructor
  · rintro ⟨a, c, k, ha, hcT, h1, h2, w⟩
    exact ⟨a, c, k, (mem_botSet_glue g hc hS).1 ha, (mem_botSet_glue g hc hT).1 hcT, h1, h2,
      w.mono (fun e he => List.mem_append.2 ((mem_botE_glue g).1 he))⟩
  · rintro ⟨a, c, k, ha, hcT, h1, h2, w⟩
    exact ⟨a, c, k, (mem_botSet_glue g hc hS).2 ha, (mem_botSet_glue g hc hT).2 hcT, h1, h2,
      w.mono (fun e he => (mem_botE_glue g).2 (List.mem_append.1 he))⟩

/-- **The glued candidate, answered from four local summaries.**  The presentation checks are
run on the glued candidate; the two route searches read only the pieces' interface summaries. -/
def askSumm (R : Pres) (tP tQ bP bQ : List (Nat × Nat × Nat)) (S T : List Nat) (ℓ : Nat) : Out :=
  if !(R.presOK && R.knownOK) then .noAdmissible
  else if !sRouteB (tP ++ tQ) S T ℓ then .determined false
  else if !R.resolved then .unsupported msgUnresolved
  else if sRouteB (bP ++ bQ) S T ℓ then .determined true
  else .underdetermined

theorem routeB_top_glue (g : GlueOK P Q I) (hc : CutOK P Q I C) {S T : List Nat}
    (hS : ∀ x ∈ S, x ∈ C) (hT : ∀ x ∈ T, x ∈ C) (ℓ : Nat) :
    routeB (P.glue Q).topE ((P.glue Q).topSet S) ((P.glue Q).topSet T) ℓ =
      sRouteB (summ (localTop P) C ℓ ++ summ (localTop Q) C ℓ) S T ℓ := by
  rw [Bool.eq_iff_iff, routeB_iff, sRouteB_iff, route_top_glue g hc hS hT ℓ,
    glue_exact (sep_localTop g hc) hS hT]

theorem routeB_bot_glue (g : GlueOK P Q I) (hc : CutOK P Q I C) {S T : List Nat}
    (hS : ∀ x ∈ S, x ∈ C) (hT : ∀ x ∈ T, x ∈ C) (ℓ : Nat) :
    routeB (P.glue Q).botE ((P.glue Q).botSet S) ((P.glue Q).botSet T) ℓ =
      sRouteB (summ (botPart P (P.glue Q).base 0) C ℓ ++
        summ (botPart Q (P.glue Q).base P.known.length) C ℓ) S T ℓ := by
  rw [Bool.eq_iff_iff, routeB_iff, sRouteB_iff, route_bot_glue g hc hS hT ℓ,
    glue_exact (sep_botPart g hc) hS hT]

/-- **The bridge** (`Form.Pres` ⟶ `Form.Assemble`): under the sealed-interior assembly scope, the exact
answer of the glued partial candidate is computed from the local summaries of the pieces' local
extremal completions. -/
theorem ask_glue (g : GlueOK P Q I) (hc : CutOK P Q I C) {S T : List Nat}
    (hS : ∀ x ∈ S, x ∈ C) (hT : ∀ x ∈ T, x ∈ C) (ℓ : Nat) :
    (P.glue Q).ask S T ℓ =
      askSumm (P.glue Q) (summ (localTop P) C ℓ) (summ (localTop Q) C ℓ)
        (summ (botPart P (P.glue Q).base 0) C ℓ)
        (summ (botPart Q (P.glue Q).base P.known.length) C ℓ) S T ℓ := by
  have hend : (P.glue Q).endpointsOK S T = true := by
    simp only [endpointsOK, List.all_eq_true, List.mem_append, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', decide_eq_false_iff_not]
    intro x hx
    have hxC : x ∈ C := by rcases hx with hx | hx; exact hS x hx; exact hT x hx
    exact ⟨cut_refs hc hxC, (hc.pts x hxC).2⟩
  unfold ask askSumm
  simp only [hend, glue_wellDeclared g, glue_struct g, Bool.not_true, Bool.false_eq_true, if_false,
    Bool.true_and, routeB_top_glue g hc hS hT ℓ, routeB_bot_glue g hc hS hT ℓ]

end Bridge

/-! ## Reuse at the presentation level

Two different things can be reused, under different conditions.

* **Route work** (`ask_glue_stored`): the four local summaries are the only inputs of the two route
  searches.  Stored summaries whose entries equal (as sets) the current pieces' summaries may be
  used for the current glued candidate — **with its current checks**: `askSumm` evaluates
  `presOK`, `knownOK` and `resolved` on the current glued presentation, and those are not
  functions of the route summaries.
* **A whole stored answer** (`ask_glue_reuse`): two assemblies `P, Q` and `P', Q'` have the same
  `Out` value when, in addition to the assembly, cut, endpoint, bound and summary conditions, the
  glued candidates' **check outcomes agree** (`presOK && knownOK` and `resolved` equal).  This is
  a sufficient contract, not an invalidation algorithm.  Both premises are needed: a change of
  `presOK && knownOK` alone or of `resolved` alone (`Form.GlueDemo` §7) can change the answer
  while every summary stays the same.

These theorems establish **equality of answers**; they make no claim that the work saved exceeds
the work of checking their premises (no speed-up is claimed).

Unchanged summaries alone do **not** preserve a stored answer: an observation inside a sealed
interior can empty the family without touching any passage between cut points (`Form.GlueDemo`
§7, where the answer before the observation is `determined true` and after it `noAdmissible`).
`Form.reuse_of_summary` is the complete-edge-list statement and carries no presentation checks. -/

/-- The summary query reads its summary only through membership. -/
theorem sRouteB_congr {L L' : List (Nat × Nat × Nat)} (h : ∀ x, x ∈ L ↔ x ∈ L') (S T : List Nat)
    (ℓ : Nat) : sRouteB L S T ℓ = sRouteB L' S T ℓ := by
  rw [Bool.eq_iff_iff, sRouteB_iff, sRouteB_iff]
  exact ⟨SRoute.mono (fun x hx => (h x).1 hx), SRoute.mono (fun x hx => (h x).2 hx)⟩

theorem mem_append_congr {α : Type} {a b a' b' : List α} (ha : ∀ x, x ∈ a ↔ x ∈ a')
    (hb : ∀ x, x ∈ b ↔ x ∈ b') : ∀ x, x ∈ a ++ b ↔ x ∈ a' ++ b' := by
  intro x; simp only [List.mem_append, ha x, hb x]

/-- `askSumm` reads its four summaries only through membership. -/
theorem askSumm_congr (R : Pres) {tP tQ bP bQ tP' tQ' bP' bQ' : List (Nat × Nat × Nat)}
    (htP : ∀ x, x ∈ tP ↔ x ∈ tP') (htQ : ∀ x, x ∈ tQ ↔ x ∈ tQ')
    (hbP : ∀ x, x ∈ bP ↔ x ∈ bP') (hbQ : ∀ x, x ∈ bQ ↔ x ∈ bQ') (S T : List Nat) (ℓ : Nat) :
    askSumm R tP tQ bP bQ S T ℓ = askSumm R tP' tQ' bP' bQ' S T ℓ := by
  unfold askSumm
  rw [sRouteB_congr (mem_append_congr htP htQ), sRouteB_congr (mem_append_congr hbP hbQ)]

/-- **Reuse of route work**: stored summaries that agree (as sets) with the current pieces'
summaries answer the current glued candidate exactly, provided its current checks are run (as
`askSumm` does).  The stored summaries may have been computed from other pieces: only their
entries, as sets, matter. -/
theorem ask_glue_stored {P Q : Pres} {I C : List Nat} (g : GlueOK P Q I) (hc : CutOK P Q I C)
    {S T : List Nat} (hS : ∀ x ∈ S, x ∈ C) (hT : ∀ x ∈ T, x ∈ C) (ℓ : Nat)
    {tP tQ bP bQ : List (Nat × Nat × Nat)}
    (htP : ∀ x, x ∈ summ (localTop P) C ℓ ↔ x ∈ tP) (htQ : ∀ x, x ∈ summ (localTop Q) C ℓ ↔ x ∈ tQ)
    (hbP : ∀ x, x ∈ summ (botPart P (P.glue Q).base 0) C ℓ ↔ x ∈ bP)
    (hbQ : ∀ x, x ∈ summ (botPart Q (P.glue Q).base P.known.length) C ℓ ↔ x ∈ bQ) :
    (P.glue Q).ask S T ℓ = askSumm (P.glue Q) tP tQ bP bQ S T ℓ := by
  rw [ask_glue g hc hS hT ℓ]
  exact askSumm_congr _ htP htQ hbP hbQ S T ℓ

/-- **Reuse of a whole answer** (sufficient contract): two assemblies over the same interface and
cut set, questions between cut points at the same bound, with equal local summaries **and stable
check outcomes** of the glued candidates, have the same `ask` answer. -/
theorem ask_glue_reuse {P Q P' Q' : Pres} {I C : List Nat}
    (g : GlueOK P Q I) (hc : CutOK P Q I C) (g' : GlueOK P' Q' I) (hc' : CutOK P' Q' I C)
    {S T : List Nat} (hS : ∀ x ∈ S, x ∈ C) (hT : ∀ x ∈ T, x ∈ C) (ℓ : Nat)
    (htP : ∀ x, x ∈ summ (localTop P') C ℓ ↔ x ∈ summ (localTop P) C ℓ)
    (htQ : ∀ x, x ∈ summ (localTop Q') C ℓ ↔ x ∈ summ (localTop Q) C ℓ)
    (hbP : ∀ x, x ∈ summ (botPart P' (P'.glue Q').base 0) C ℓ ↔
      x ∈ summ (botPart P (P.glue Q).base 0) C ℓ)
    (hbQ : ∀ x, x ∈ summ (botPart Q' (P'.glue Q').base P'.known.length) C ℓ ↔
      x ∈ summ (botPart Q (P.glue Q).base P.known.length) C ℓ)
    (hpk : ((P'.glue Q').presOK && (P'.glue Q').knownOK) = ((P.glue Q).presOK && (P.glue Q).knownOK))
    (hres : (P'.glue Q').resolved = (P.glue Q).resolved) :
    (P'.glue Q').ask S T ℓ = (P.glue Q).ask S T ℓ := by
  rw [ask_glue_stored g' hc' hS hT ℓ htP htQ hbP hbQ, ask_glue g hc hS hT ℓ]
  unfold askSumm
  rw [hpk, hres]

/-- The checks are needed: with unchanged summaries the answer is `askSumm` with the **current**
checks, so a change of `presOK && knownOK` alone can change the answer (`Form.GlueDemo` §7). -/
theorem ask_glue_checks {P Q : Pres} {I C : List Nat} (g : GlueOK P Q I) (hc : CutOK P Q I C)
    {S T : List Nat} (hS : ∀ x ∈ S, x ∈ C) (hT : ∀ x ∈ T, x ∈ C) (ℓ : Nat)
    (h : ((P.glue Q).presOK && (P.glue Q).knownOK) = false) :
    (P.glue Q).ask S T ℓ = .noAdmissible := by
  rw [ask_glue g hc hS hT ℓ]
  unfold askSumm
  simp [h]

/-! ## Executable premise check -/

/-- The executable check of the sealed-interior assembly scope.  A name shared outside the declared
interface is refused here: identity is never inferred from coincident numbers. -/
def glueB (P Q : Pres) (I : List Nat) : Bool :=
  P.wellDeclared && Q.wellDeclared &&
  P.refs.all (fun x => !decide (x ∈ Q.refs) || decide (x ∈ I)) &&
  I.all (fun x => decide (x ∈ P.refs) && P.isPoint x && (P.parentOf x).isNone &&
    decide (x ∈ P.closedB) && !decide (x ∈ P.unsettled)) &&
  I.all (fun x => decide (x ∈ Q.refs) && Q.isPoint x && (Q.parentOf x).isNone &&
    decide (x ∈ Q.closedB) && !decide (x ∈ Q.unsettled)) &&
  P.refs.all (fun h => !P.isHolder h || decide (h ∈ I) || (P.ups h).any (fun x => decide (x ∈ P.closedB))) &&
  Q.refs.all (fun h => !Q.isHolder h || decide (h ∈ I) || (Q.ups h).any (fun x => decide (x ∈ Q.closedB))) &&
  (P.known ++ P.possible ++ P.excluded).all (fun e => !(decide (e.1 ∈ I) && decide (e.2 ∈ I))) &&
  (Q.known ++ Q.possible ++ Q.excluded).all (fun e => !(decide (e.1 ∈ I) && decide (e.2 ∈ I)))

theorem glueB_sound {P Q : Pres} {I : List Nat} (h : glueB P Q I = true) : GlueOK P Q I := by
  unfold glueB at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨wdP, wdQ⟩, hA⟩, hB⟩, hC⟩, hD⟩, hE⟩, hF⟩, hG⟩ := h
  rw [List.all_eq_true] at hA hB hC hD hE hF hG
  refine ⟨wdP, wdQ, fun x hp hq => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx hH hI => ?_,
    fun x hx hH hI => ?_, fun e he hab => ?_, fun e he hab => ?_⟩
  · have := hA x hp; simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq] at this
    rcases this with h | h; exact absurd hq h; exact h
  · have := hB x hx
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none, Bool.not_eq_true',
      decide_eq_false_iff_not] at this
    obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := this; exact ⟨a, b, c, d, e⟩
  · have := hC x hx
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none, Bool.not_eq_true',
      decide_eq_false_iff_not] at this
    obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := this; exact ⟨a, b, c, d, e⟩
  · have := hD x hx
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.any_eq_true] at this
    rcases this with (h | h) | h
    · rw [hH] at h; cases h
    · exact absurd h hI
    · exact h
  · have := hE x hx
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.any_eq_true] at this
    rcases this with (h | h) | h
    · rw [hH] at h; cases h
    · exact absurd h hI
    · exact h
  · have := hF e he
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at this
    rcases this with h | h; exact h hab.1; exact h hab.2
  · have := hG e he
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at this
    rcases this with h | h; exact h hab.1; exact h hab.2

/-- The executable check of a cut set. -/
def cutB (P Q : Pres) (I C : List Nat) : Bool :=
  I.all (fun x => decide (x ∈ C)) &&
  C.all (fun x => (P.glue Q).isPoint x && !decide (x ∈ (P.glue Q).unsettled))

theorem cutB_sound {P Q : Pres} {I C : List Nat} (h : cutB P Q I C = true) : CutOK P Q I C := by
  simp only [cutB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not] at h
  exact ⟨h.1, h.2⟩

end Pres
end Form
