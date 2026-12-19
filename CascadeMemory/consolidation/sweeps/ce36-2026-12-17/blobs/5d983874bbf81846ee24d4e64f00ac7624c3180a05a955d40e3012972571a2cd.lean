import Cascade.Standin
import Inquiry.Closure

/-!
# Cascade.Standin.Presence — route questions whose endpoints may be absent and whose edges may be gated

`Cascade.Standin` answers the bounded route question over a union of stand-ins when every named
endpoint is known present and every edge is ungated.  This module removes both restrictions without
changing what the question asks.

**The question.**  The route question from `S` to `T` presupposes that **its endpoints exist** (the
presupposition named by `Standin.endpointsPresent`): in a completion where some named endpoint is
absent its answer is `inapplicable`; where they are all present it is `yes` or `no` according to
the gated walk (`Ops.LinkQ`) in the world at hand (`answerAt`).  "No route" and "no such endpoint"
are therefore never conflated.

**The family.**  A question ranges over the alternatives of a union; each alternative is a stand-in
together with a condition on the worlds that go with it (`Alt`).  With a world input `I`, the family
of an alternative is the product of its completions with the admissible worlds of `I` satisfying its
condition; a finite union of such products expresses **correlation between structure and gates**
(an unknown edge present only in some worlds) exactly.  Without a world input, the worlds are
unconstrained, and a question is answered only when every edge is ungated (the gates' meaning is
otherwise not supplied).

**The theorems.**

* `presenceYes_iff`, `presenceNo_iff`, `presenceInap_iff` — for one alternative, each answer is possible iff
  it is realized by a **named completion**: the top `(upSlots, hiN)` for `yes`, the middle
  `(upSlots, known)` for `no`, the bottom `(minSlots, known)` for `inapplicable` — each with some
  world of the alternative.  The correlation between member presence and edge presence inside one
  stand-in (an edge exists only on present members) is respected: these completions are members of
  the family (`top_mem`, `mid_mem`, `bot_mem`).
* `worldYes_iff`, `worldNo_iff` — the world part of each search is the possible `yes` of a polar
  question over the world input (`Cascade.semanticAnswer`), built from the gated walk formula
  `Prep.gReach1`; the procedure decides it with the certified relevance closure
  (`Inquiry.closureRun_sound`).
* `interval_needs_independence` — the two-graph reduction is **not** valid for a family in which
  edge presence and gate value are correlated: a family exists whose top graph has a gated route in
  an admissible world although no member of the family realizes one.  The product form of each
  alternative is the condition under which the reduction holds.
* `askUnion_*` — the procedure over a union is exact: `noAdmissible` iff the family is empty,
  `determined a` iff every member answers `a`, `underdetermined` with a realized witness completion
  for every possible answer and `none` for every impossible one.
* `answerAt_restrict` — on a question whose endpoints are known present in every alternative, no
  member answers `inapplicable`, and the answer is the gated route itself: the extension is
  conservative.
-/

namespace Cascade.Standin
open Cascade Prep

variable {n : Nat}

/-! ## The answer in one completion and one world -/

/-- Every slot of `E` is present in `P`. -/
def AllPresent (P E : List (Fin n)) : Prop := ∀ x ∈ E, x ∈ P

instance (P E : List (Fin n)) : Decidable (AllPresent P E) :=
  inferInstanceAs (Decidable (∀ x ∈ E, x ∈ P))

theorem allPresent_mono {P Q E : List (Fin n)} (h : ∀ u ∈ P, u ∈ Q) (hp : AllPresent P E) :
    AllPresent Q E := fun x hx => h x (hp x hx)

open Classical in
/-- **The route question with its presupposition**, in one completion `c` and one world `W`. -/
noncomputable def answerAt (S T : List (Fin n)) (ℓ : Nat) (c : List (Fin n) × List GEdge) (W : World) :
    Ans :=
  if AllPresent c.1 (S ++ T) then (if Ops.LinkQ W n ℓ S T c.2 then .yes else .no) else .inapplicable

theorem answerAt_yes {S T : List (Fin n)} {ℓ : Nat} {c : List (Fin n) × List GEdge} {W : World} :
    answerAt S T ℓ c W = .yes ↔ AllPresent c.1 (S ++ T) ∧ Ops.LinkQ W n ℓ S T c.2 := by
  unfold answerAt; split <;> (try split) <;> simp_all

theorem answerAt_no {S T : List (Fin n)} {ℓ : Nat} {c : List (Fin n) × List GEdge} {W : World} :
    answerAt S T ℓ c W = .no ↔ AllPresent c.1 (S ++ T) ∧ ¬ Ops.LinkQ W n ℓ S T c.2 := by
  unfold answerAt; split <;> (try split) <;> simp_all

theorem answerAt_inap {S T : List (Fin n)} {ℓ : Nat} {c : List (Fin n) × List GEdge} {W : World} :
    answerAt S T ℓ c W = .inapplicable ↔ ¬ AllPresent c.1 (S ++ T) := by
  unfold answerAt; split <;> (try split) <;> simp_all

/-! ## The three named completions -/

/-- The slots present in **every** completion: the known-present slots and the slots a known edge
touches. -/
def minSlots (p : Standin n) : List (Fin n) :=
  p.presentLo ++ p.upSlots.filter (fun u => p.known.any (fun e => u.val == e.src || u.val == e.dst))

theorem onSlots_iff {P : List (Fin n)} {e : GEdge} :
    onSlots P e = true ↔ (∃ u ∈ P, u.val = e.src) ∧ ∃ v ∈ P, v.val = e.dst := by
  simp [onSlots]

theorem edgeOK_onSlots {p : Standin n} {e : GEdge} (h : p.edgeOK e = true) :
    onSlots p.upSlots e = true := ((edgeOK_iff p e).mp h).1

theorem top_mem (p : Standin n) (hok : p.loOK = true) : (p.upSlots, p.hiN) ∈ p.Γ := by
  refine ⟨fun u hu => List.mem_append_left _ hu, fun u hu => hu, known_sub_hiN p hok, ?_, ?_, ?_⟩
  · intro e he
    simp only [Standin.hiN, List.mem_filter, List.mem_append] at he
    exact he.1
  · intro e he
    simp only [Standin.hiN, List.mem_filter] at he
    exact ((edgeOK_iff p e).mp he.2).2
  · intro e he
    simp only [Standin.hiN, List.mem_filter] at he
    exact edgeOK_onSlots he.2

-- REUSE whole-goal probe: Cascade.Standin.mid_mem
set_option maxHeartbeats 80000 in
#time example (p : Standin n) (hok : p.loOK = true) : (p.upSlots, p.known) ∈ p.Γ := by
  first | exact? | (intros; exact?)
-- REUSE end probe: Cascade.Standin.mid_mem
theorem mid_mem (p : Standin n) (hok : p.loOK = true) : (p.upSlots, p.known) ∈ p.Γ := by
  have hk : ∀ e ∈ p.known, p.edgeOK e = true := fun e he => List.all_eq_true.mp hok e he
  exact ⟨fun u hu => List.mem_append_left _ hu, fun u hu => hu, fun e he => he,
    fun e he => Or.inl he, fun e he => ((edgeOK_iff p e).mp (hk e he)).2,
    fun e he => edgeOK_onSlots (hk e he)⟩

theorem bot_mem (p : Standin n) (hok : p.loOK = true) : (p.minSlots, p.known) ∈ p.Γ := by
  have hk : ∀ e ∈ p.known, p.edgeOK e = true := fun e he => List.all_eq_true.mp hok e he
  refine ⟨fun u hu => List.mem_append_left _ hu, ?_, fun e he => he, fun e he => Or.inl he,
    fun e he => ((edgeOK_iff p e).mp (hk e he)).2, ?_⟩
  · intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact List.mem_append_left _ hu
    · exact (List.mem_filter.mp hu).1
  · intro e he
    obtain ⟨⟨u, hu, hus⟩, ⟨v, hv, hvd⟩⟩ := onSlots_iff.mp (edgeOK_onSlots (hk e he))
    refine onSlots_iff.mpr ⟨⟨u, ?_, hus⟩, ⟨v, ?_, hvd⟩⟩
    · refine List.mem_append_right _ (List.mem_filter.mpr ⟨hu, ?_⟩)
      exact List.any_eq_true.mpr ⟨e, he, by simp [hus]⟩
    · refine List.mem_append_right _ (List.mem_filter.mpr ⟨hv, ?_⟩)
      exact List.any_eq_true.mpr ⟨e, he, by simp [hvd]⟩

/-- The bottom slots are present in every completion. -/
theorem minSlots_sub {p : Standin n} {c : List (Fin n) × List GEdge} (hc : c ∈ p.Γ) :
    ∀ u ∈ p.minSlots, u ∈ c.1 := by
  obtain ⟨hlo, hup, hkn, -, -, hon⟩ := hc
  intro u hu
  rcases List.mem_append.mp hu with hu | hu
  · exact hlo u hu
  · obtain ⟨-, ht⟩ := List.mem_filter.mp hu
    obtain ⟨e, he, hb⟩ := List.any_eq_true.mp ht
    obtain ⟨⟨u', hu', hs⟩, ⟨v', hv', hd⟩⟩ := onSlots_iff.mp (hon e (hkn e he))
    simp only [Bool.or_eq_true, beq_iff_eq] at hb
    rcases hb with hb | hb
    · have : u' = u := Fin.ext (hs.trans hb.symm)
      exact this ▸ hu'
    · have : v' = u := Fin.ext (hd.trans hb.symm)
      exact this ▸ hv'

/-! ## One alternative: each possible answer is realized by a named completion -/

/-- The family of one alternative under a world predicate. -/
def familyWith (p : Standin n) (Wok : World → Prop) : Set ((List (Fin n) × List GEdge) × World) :=
  {x | x.1 ∈ p.Γ ∧ Wok x.2}

theorem presenceYes_iff (p : Standin n) (Wok : World → Prop) (S T : List (Fin n)) (ℓ : Nat) :
    (∃ x ∈ familyWith p Wok, answerAt S T ℓ x.1 x.2 = .yes) ↔
      p.loOK = true ∧ AllPresent p.upSlots (S ++ T) ∧ ∃ W, Wok W ∧ Ops.LinkQ W n ℓ S T p.hiN := by
  constructor
  · rintro ⟨⟨c, W⟩, ⟨hc, hW⟩, h⟩
    obtain ⟨hp, hq⟩ := answerAt_yes.mp h
    obtain ⟨hok, -, hhi⟩ := (edges_family p c.2).mp ⟨c.1, hc⟩
    exact ⟨hok, allPresent_mono hc.2.1 hp, W, hW, linkQ_mono hhi hq⟩
  · rintro ⟨hok, hp, W, hW, hq⟩
    exact ⟨((p.upSlots, p.hiN), W), ⟨top_mem p hok, hW⟩, answerAt_yes.mpr ⟨hp, hq⟩⟩

theorem presenceNo_iff (p : Standin n) (Wok : World → Prop) (S T : List (Fin n)) (ℓ : Nat) :
    (∃ x ∈ familyWith p Wok, answerAt S T ℓ x.1 x.2 = .no) ↔
      p.loOK = true ∧ AllPresent p.upSlots (S ++ T) ∧ ∃ W, Wok W ∧ ¬ Ops.LinkQ W n ℓ S T p.known := by
  constructor
  · rintro ⟨⟨c, W⟩, ⟨hc, hW⟩, h⟩
    obtain ⟨hp, hq⟩ := answerAt_no.mp h
    obtain ⟨hok, hkn, -⟩ := (edges_family p c.2).mp ⟨c.1, hc⟩
    exact ⟨hok, allPresent_mono hc.2.1 hp, W, hW, fun h' => hq (linkQ_mono hkn h')⟩
  · rintro ⟨hok, hp, W, hW, hq⟩
    exact ⟨((p.upSlots, p.known), W), ⟨mid_mem p hok, hW⟩, answerAt_no.mpr ⟨hp, hq⟩⟩

theorem presenceInap_iff (p : Standin n) (Wok : World → Prop) (S T : List (Fin n)) (ℓ : Nat) :
    (∃ x ∈ familyWith p Wok, answerAt S T ℓ x.1 x.2 = .inapplicable) ↔
      p.loOK = true ∧ ¬ AllPresent p.minSlots (S ++ T) ∧ ∃ W, Wok W := by
  constructor
  · rintro ⟨⟨c, W⟩, ⟨hc, hW⟩, h⟩
    obtain ⟨hok, -, -⟩ := (edges_family p c.2).mp ⟨c.1, hc⟩
    exact ⟨hok, fun hp => (answerAt_inap.mp h) (allPresent_mono (minSlots_sub hc) hp), W, hW⟩
  · rintro ⟨hok, hp, W, hW⟩
    exact ⟨((p.minSlots, p.known), W), ⟨bot_mem p hok, hW⟩, answerAt_inap.mpr hp⟩

/-- A member's answer is one of three. -/
theorem answerAt_cases (S T : List (Fin n)) (ℓ : Nat) (c : List (Fin n) × List GEdge) (W : World) :
    answerAt S T ℓ c W = .yes ∨ answerAt S T ℓ c W = .no ∨ answerAt S T ℓ c W = .inapplicable := by
  cases answerAt S T ℓ c W <;> simp

/-! ## Conservativity on the supported class -/

/-- **Conservative extension.**  When the endpoints are known present, no member answers
`inapplicable`, and on ungated edges the answer is the gate-free route of `Cascade.Standin`. -/
theorem answerAt_restrict {p : Standin n} {S T : List (Fin n)} {ℓ : Nat}
    (hpres : p.endpointsPresent S T = true) {c : List (Fin n) × List GEdge} (hc : c ∈ p.Γ)
    (W : World) (hu : Ungated c.2) :
    answerAt S T ℓ c W = (if routeB n c.2 S T ℓ then .yes else .no) := by
  have hall : AllPresent c.1 (S ++ T) := by
    intro x hx
    have : decide (x ∈ p.presentLo) = true := List.all_eq_true.mp hpres x hx
    exact hc.1 x (of_decide_eq_true this)
  unfold answerAt
  rw [if_pos hall]
  by_cases hq : ULinkQ n ℓ S T c.2
  · rw [if_pos ((ulinkQ_iff_linkQ hu).mp hq), routeB_iff.mpr hq]; rfl
  · rw [if_neg (fun h => hq ((ulinkQ_iff_linkQ hu).mpr h)), routeB_false_iff.mpr hq]; rfl

/-! ## The world searches as polar questions -/

/-- The gated route formula of an edge list: some source reaches some target in `1 … ℓ` steps. -/
def routeFml (n ℓ : Nat) (S T : List (Fin n)) (es : List GEdge) : Fml :=
  ((S.flatMap (fun a => T.map (fun z => (a, z)))).map (fun az => gReach1 n es az.2 ℓ az.1)).foldr
    Fml.or .ff

theorem fsem_routeFml (I : Input) (W : World) (L : List Law) (env : List Nat) (n ℓ : Nat)
    (S T : List (Fin n)) (es : List GEdge) :
    fsem I W L env (routeFml n ℓ S T es) ↔ Ops.LinkQ W n ℓ S T es := by
  unfold routeFml Ops.LinkQ
  rw [fsem_orFold]
  constructor
  · rintro ⟨⟨a, z⟩, hm, h⟩
    simp only [List.mem_flatMap, List.mem_map] at hm
    obtain ⟨a', ha, z', hz, he⟩ := hm
    cases he
    obtain ⟨k, h1, h2, w⟩ := (fsem_gReach1 I W L env es z ℓ a).mp h
    exact ⟨a, ha, z, hz, k, h1, h2, w⟩
  · rintro ⟨a, ha, z, hz, k, h1, h2, w⟩
    exact ⟨(a, z), List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨z, hz, rfl⟩⟩,
      (fsem_gReach1 I W L env es z ℓ a).mpr ⟨k, h1, h2, w⟩⟩

/-- The world question of an alternative: presupposition its condition, body the gated route on
`es`. -/
def worldQ (n ℓ : Nat) (S T : List (Fin n)) (cond : Fml) (es : List GEdge) : Question :=
  ⟨cond, routeFml n ℓ S T es⟩

/-- The worlds of an alternative with condition `cond` over the world input `I`. -/
def WorldsOf (I : Input) (cond : Fml) (W : World) : Prop := Admissible I W ∧ fsem I W I.laws [] cond

theorem worldYes_iff (I : Input) (n ℓ : Nat) (S T : List (Fin n)) (cond : Fml) (es : List GEdge) :
    PossibleAns I (worldQ n ℓ S T cond es) .yes ↔ ∃ W, WorldsOf I cond W ∧ Ops.LinkQ W n ℓ S T es := by
  unfold PossibleAns
  constructor
  · rintro ⟨W, hW, h⟩
    unfold answerOf worldQ at h
    split at h
    · split at h
      · rename_i h1 h2
        exact ⟨W, ⟨hW, h1⟩, (fsem_routeFml I W I.laws [] n ℓ S T es).mp h2⟩
      · cases h
    · cases h
  · rintro ⟨W, ⟨hW, hc⟩, hq⟩
    refine ⟨W, hW, ?_⟩
    unfold answerOf worldQ
    rw [if_pos hc, if_pos ((fsem_routeFml I W I.laws [] n ℓ S T es).mpr hq)]

theorem worldNo_iff (I : Input) (n ℓ : Nat) (S T : List (Fin n)) (cond : Fml) (es : List GEdge) :
    PossibleAns I (worldQ n ℓ S T cond es) .no ↔ ∃ W, WorldsOf I cond W ∧ ¬ Ops.LinkQ W n ℓ S T es := by
  unfold PossibleAns
  constructor
  · rintro ⟨W, hW, h⟩
    unfold answerOf worldQ at h
    split at h
    · split at h
      · cases h
      · rename_i h1 h2
        exact ⟨W, ⟨hW, h1⟩, fun hq => h2 ((fsem_routeFml I W I.laws [] n ℓ S T es).mpr hq)⟩
    · cases h
  · rintro ⟨W, ⟨hW, hc⟩, hq⟩
    refine ⟨W, hW, ?_⟩
    unfold answerOf worldQ
    rw [if_pos hc, if_neg (fun h => hq ((fsem_routeFml I W I.laws [] n ℓ S T es).mp h))]

/-- Some world of the alternative exists iff the world question has a `yes` or a `no`. -/
theorem worldsNonempty_iff (I : Input) (n ℓ : Nat) (S T : List (Fin n)) (cond : Fml) (es : List GEdge) :
    (∃ W, WorldsOf I cond W) ↔
      PossibleAns I (worldQ n ℓ S T cond es) .yes ∨ PossibleAns I (worldQ n ℓ S T cond es) .no := by
  rw [worldYes_iff, worldNo_iff]
  constructor
  · rintro ⟨W, hW⟩
    by_cases hq : Ops.LinkQ W n ℓ S T es
    · exact Or.inl ⟨W, hW, hq⟩
    · exact Or.inr ⟨W, hW, hq⟩
  · rintro (⟨W, hW, -⟩ | ⟨W, hW, -⟩) <;> exact ⟨W, hW⟩

/-! ## Structure and gates must be independent within an alternative -/

/-- **The two-graph reduction needs independence.**  A family of (edge list, world) pairs in which
an edge is present exactly in the worlds whose gate closes it: the top graph has a gated route in a
world of the family, yet no member of the family has one. -/
theorem interval_needs_independence :
    ∃ (F : Set (List GEdge × World)) (hi : List GEdge) (S T : List (Fin 2)),
      (∀ x ∈ F, ∀ e ∈ x.1, e ∈ hi) ∧ (∃ x ∈ F, Ops.LinkQ x.2 2 1 S T hi) ∧
        ¬ ∃ x ∈ F, Ops.LinkQ x.2 2 1 S T x.1 := by
  let g : Gate := .attr 0 0 true
  let e : GEdge := ⟨0, 1, g⟩
  let Wopen : World := ⟨fun _ => some 0, fun _ => true, fun _ _ => true⟩
  let Wshut : World := ⟨fun _ => some 0, fun _ => true, fun _ _ => false⟩
  refine ⟨{([e], Wshut), ([], Wopen)}, [e], [⟨0, by decide⟩], [⟨1, by decide⟩], ?_, ?_, ?_⟩
  · rintro x hx f hf
    rcases hx with rfl | hx
    · exact hf
    · rw [Set.mem_singleton_iff] at hx; subst hx; cases hf
  · refine ⟨([], Wopen), Or.inr rfl, ⟨0, by decide⟩, by simp, ⟨1, by decide⟩, by simp, 1, le_refl _,
      le_refl _, ?_⟩
    exact GWalk.cons e (by simp [e]) rfl rfl ⟨0, rfl, rfl⟩ (GWalk.nil _)
  · rintro ⟨x, hx, a, ha, z, hz, k, h1, h2, w⟩
    rcases hx with rfl | hx
    · cases w with
      | nil => omega
      | cons f hf _ _ hg _ =>
        simp only [List.mem_singleton] at hf; subst hf
        obtain ⟨b, -, hv⟩ := hg
        simp [Wshut] at hv
    · rw [Set.mem_singleton_iff] at hx; subst hx
      cases w with
      | nil => omega
      | cons f hf _ _ _ _ => cases hf


/-! ## The question over a union, and its family -/

/-- The worlds of a gated question: an input whose admissible worlds value the gates, and for each
alternative (by position; `tt` when absent) a condition on its worlds. -/
structure Worlds where
  I : Input
  conds : List Fml := []

/-- The world condition of alternative `k`. -/
def Worlds.cond (w : Worlds) (k : Nat) : Fml := w.conds.getD k .tt

/-- The worlds of alternative `k`: unconstrained without a world input. -/
def worldOK : Option Worlds → Nat → World → Prop
  | none, _, _ => True
  | some w, k, W => WorldsOf w.I (w.cond k) W

/-- **The family of a union question**: a completion of some alternative together with a world of
that alternative. -/
def unionFamily (ps : List (Standin n)) (w : Option Worlds) :
    Set ((List (Fin n) × List GEdge) × World) :=
  {x | ∃ k p, ps[k]? = some p ∧ x ∈ familyWith p (worldOK w k)}

/-- Every edge of every alternative is ungated. -/
def allUngated (ps : List (Standin n)) : Bool := ps.all (·.ungated)

/-- The gates' meaning is supplied: a world input is given, or no edge is gated. -/
def gatesSupplied (ps : List (Standin n)) (w : Option Worlds) : Bool := w.isSome || allUngated ps

/-! ## Witness triples -/

/-- A witness completion (or none) for each answer. -/
structure Witnesses (n : Nat) where
  yes : Option (List (Fin n) × List GEdge)
  no : Option (List (Fin n) × List GEdge)
  inap : Option (List (Fin n) × List GEdge)
  deriving Repr, DecidableEq

def Witnesses.get (t : Witnesses n) : Ans → Option (List (Fin n) × List GEdge)
  | .yes => t.yes
  | .no => t.no
  | .inapplicable => t.inap

/-- `t` records exactly the possible answers of a family, with a realized witness for each. -/
def WitnessSpec (F : Set ((List (Fin n) × List GEdge) × World)) (S T : List (Fin n)) (ℓ : Nat)
    (t : Witnesses n) : Prop :=
  ∀ a, (∀ c, t.get a = some c → ∃ W, (c, W) ∈ F ∧ answerAt S T ℓ c W = a) ∧
    (t.get a = none → ¬ ∃ x ∈ F, answerAt S T ℓ x.1 x.2 = a)

def Witnesses.none' : Witnesses n := ⟨none, none, none⟩

/-- Join two triples, keeping the first witness of each answer. -/
def Witnesses.join (t u : Witnesses n) : Witnesses n := ⟨t.yes.orElse (fun _ => u.yes), t.no.orElse (fun _ => u.no),
  t.inap.orElse (fun _ => u.inap)⟩

theorem Witnesses.join_get (t u : Witnesses n) (a : Ans) :
    (t.join u).get a = (t.get a).orElse (fun _ => u.get a) := by cases a <;> rfl

-- REUSE whole-goal probe: Cascade.Standin.witnessSpec_join
set_option maxHeartbeats 80000 in
#time example {F G : Set ((List (Fin n) × List GEdge) × World)} {S T : List (Fin n)}
    {ℓ : Nat} {t u : Witnesses n} (ht : WitnessSpec F S T ℓ t) (hu : WitnessSpec G S T ℓ u) :
    WitnessSpec (F ∪ G) S T ℓ (t.join u) := by
  first | exact? | (intros; exact?)
-- REUSE end probe: Cascade.Standin.witnessSpec_join
theorem witnessSpec_join {F G : Set ((List (Fin n) × List GEdge) × World)} {S T : List (Fin n)}
    {ℓ : Nat} {t u : Witnesses n} (ht : WitnessSpec F S T ℓ t) (hu : WitnessSpec G S T ℓ u) :
    WitnessSpec (F ∪ G) S T ℓ (t.join u) := by
  intro a
  rw [Witnesses.join_get]
  refine ⟨fun c hc => ?_, fun hn => ?_⟩
  · cases h : t.get a with
    | some c' =>
      rw [h] at hc; simp only [Option.orElse_some, Option.some.injEq] at hc; subst hc
      obtain ⟨W, hW, hx⟩ := (ht a).1 _ h
      exact ⟨W, Or.inl hW, hx⟩
    | none =>
      rw [h] at hc; simp only [Option.orElse_none] at hc
      obtain ⟨W, hW, hx⟩ := (hu a).1 c hc
      exact ⟨W, Or.inr hW, hx⟩
  · cases h : t.get a with
    | some c' => rw [h] at hn; simp at hn
    | none =>
      rw [h] at hn; simp only [Option.orElse_none] at hn
      rintro ⟨x, hx | hx, hax⟩
      · exact (ht a).2 h ⟨x, hx, hax⟩
      · exact (hu a).2 hn ⟨x, hx, hax⟩

theorem witnessSpec_empty {S T : List (Fin n)} {ℓ : Nat} : WitnessSpec ∅ S T ℓ (Witnesses.none' : Witnesses n) := by
  intro a
  refine ⟨fun c hc => ?_, fun _ => ?_⟩
  · cases a <;> cases hc
  · rintro ⟨x, hx, -⟩; exact hx

/-! ## One alternative, decided -/

/-- The triple of one alternative from three tests: the endpoints' possible presence on the
top slots, the presence of every endpoint on the bottom slots, and the world part of each search. -/
def witnessesOf (p : Standin n) (S T : List (Fin n)) (yesW noW nonempty : Bool) : Witnesses n :=
  if p.loOK then
    ⟨if decide (AllPresent p.upSlots (S ++ T)) && yesW then some (p.upSlots, p.hiN) else none,
     if decide (AllPresent p.upSlots (S ++ T)) && noW then some (p.upSlots, p.known) else none,
     if !decide (AllPresent p.minSlots (S ++ T)) && nonempty then some (p.minSlots, p.known) else none⟩
  else Witnesses.none'

-- REUSE whole-goal probe: Cascade.Standin.witnessesOf_spec
set_option maxHeartbeats 80000 in
#time example (p : Standin n) (Wok : World → Prop) (S T : List (Fin n)) (ℓ : Nat)
    (yesW noW nonempty : Bool)
    (hy : yesW = true ↔ ∃ W, Wok W ∧ Ops.LinkQ W n ℓ S T p.hiN)
    (hn : noW = true ↔ ∃ W, Wok W ∧ ¬ Ops.LinkQ W n ℓ S T p.known)
    (he : nonempty = true ↔ ∃ W, Wok W) :
    WitnessSpec (familyWith p Wok) S T ℓ (witnessesOf p S T yesW noW nonempty) := by
  first | exact? | (intros; exact?)
-- REUSE end probe: Cascade.Standin.witnessesOf_spec
/-- **One alternative is decided exactly** by its three named completions, given the world part of
each search. -/
theorem witnessesOf_spec (p : Standin n) (Wok : World → Prop) (S T : List (Fin n)) (ℓ : Nat)
    (yesW noW nonempty : Bool)
    (hy : yesW = true ↔ ∃ W, Wok W ∧ Ops.LinkQ W n ℓ S T p.hiN)
    (hn : noW = true ↔ ∃ W, Wok W ∧ ¬ Ops.LinkQ W n ℓ S T p.known)
    (he : nonempty = true ↔ ∃ W, Wok W) :
    WitnessSpec (familyWith p Wok) S T ℓ (witnessesOf p S T yesW noW nonempty) := by
  intro a
  by_cases hok : p.loOK = true
  · have hY := presenceYes_iff p Wok S T ℓ
    have hN := presenceNo_iff p Wok S T ℓ
    have hI := presenceInap_iff p Wok S T ℓ
    cases a with
    | yes =>
      simp only [witnessesOf, hok, ↓reduceIte, Witnesses.get]
      by_cases hc : (decide (AllPresent p.upSlots (S ++ T)) && yesW) = true
      · rw [if_pos hc]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        refine ⟨fun c h => ?_, fun h => (by cases h)⟩
        cases h
        obtain ⟨W, hW, hq⟩ := hy.mp hc.2
        exact ⟨W, ⟨top_mem p hok, hW⟩, answerAt_yes.mpr ⟨hc.1, hq⟩⟩
      · rw [if_neg hc]
        refine ⟨fun c h => (by cases h), fun _ h => hc ?_⟩
        obtain ⟨-, hp, hw⟩ := hY.mp h
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hp, hy.mpr hw⟩
    | no =>
      simp only [witnessesOf, hok, ↓reduceIte, Witnesses.get]
      by_cases hc : (decide (AllPresent p.upSlots (S ++ T)) && noW) = true
      · rw [if_pos hc]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        refine ⟨fun c h => ?_, fun h => (by cases h)⟩
        cases h
        obtain ⟨W, hW, hq⟩ := hn.mp hc.2
        exact ⟨W, ⟨mid_mem p hok, hW⟩, answerAt_no.mpr ⟨hc.1, hq⟩⟩
      · rw [if_neg hc]
        refine ⟨fun c h => (by cases h), fun _ h => hc ?_⟩
        obtain ⟨-, hp, hw⟩ := hN.mp h
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hp, hn.mpr hw⟩
    | inapplicable =>
      simp only [witnessesOf, hok, ↓reduceIte, Witnesses.get]
      by_cases hc : (!decide (AllPresent p.minSlots (S ++ T)) && nonempty) = true
      · rw [if_pos hc]
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hc
        refine ⟨fun c h => ?_, fun h => (by cases h)⟩
        cases h
        obtain ⟨W, hW⟩ := he.mp hc.2
        exact ⟨W, ⟨bot_mem p hok, hW⟩, answerAt_inap.mpr hc.1⟩
      · rw [if_neg hc]
        refine ⟨fun c h => (by cases h), fun _ h => hc ?_⟩
        obtain ⟨-, hp, hw⟩ := hI.mp h
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
        exact ⟨hp, he.mpr hw⟩
  · have hok' : p.loOK = false := by simpa using hok
    have hemp : familyWith p Wok = ∅ := by
      ext x; simp only [familyWith, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hc _; rw [family_empty_iff p |>.mpr hok'] at hc; exact hc
    simp only [witnessesOf, hok', Bool.false_eq_true, ↓reduceIte]
    rw [hemp]; exact witnessSpec_empty a

/-! ## The world part, decided -/

/-- The world part of one alternative's searches.  Without a world input the edges must be
ungated (the gates' meaning is otherwise not supplied); with one, ungated alternatives need one
search (does some world of the alternative exist?) and gated ones two (the world questions of the
top and of the known edge lists), each by the relevance closure with state allowance `b`.  A stop
at the allowance is reported as such. -/
def worldPart (w : Option Worlds) (k : Nat) (p : Standin n) (S T : List (Fin n)) (ℓ b : Nat) :
    Except String (Bool × Bool × Bool) :=
  match w with
  | none =>
    if p.ungated then .ok (routeB n p.hiN S T ℓ, !routeB n p.known S T ℓ, true)
    else .error "gated stand-in edges: the gates' meaning (a world input) is not supplied"
  | some wd =>
    if p.ungated then
      match Inquiry.closureRun wd.I ⟨wd.cond k, .tt⟩ (some b) with
      | .verdict v =>
        let ne := v.poss.yes
        .ok (ne && routeB n p.hiN S T ℓ, ne && !routeB n p.known S T ℓ, ne)
      | _ => .error "world search (does a world of the alternative exist?)"
    else
      match Inquiry.closureRun wd.I (worldQ n ℓ S T (wd.cond k) p.hiN) (some b),
          Inquiry.closureRun wd.I (worldQ n ℓ S T (wd.cond k) p.known) (some b) with
      | .verdict vh, .verdict vk => .ok (vh.poss.yes, vk.poss.no, vh.poss.yes || vh.poss.no)
      | _, _ => .error "world search (gated route on the top or the known edges)"

theorem linkQ_iff_ulinkQ_of_ungated {W : World} {p : Standin n} (hu : p.ungated = true)
    {S T : List (Fin n)} {ℓ : Nat} {es : List GEdge} (hes : ∀ e ∈ es, e ∈ p.hiN) :
    Ops.LinkQ W n ℓ S T es ↔ ULinkQ n ℓ S T es :=
  (ulinkQ_iff_linkQ (fun e he => ungated_hiN p hu e (hes e he))).symm

theorem possYes_tt_iff (I : Input) (c : Fml) :
    PossibleAns I ⟨c, .tt⟩ .yes ↔ ∃ W, WorldsOf I c W := by
  unfold PossibleAns
  constructor
  · rintro ⟨W, hW, h⟩
    unfold answerOf at h
    split at h
    · rename_i hc; exact ⟨W, hW, hc⟩
    · cases h
  · rintro ⟨W, hW, hc⟩
    refine ⟨W, hW, ?_⟩
    unfold answerOf
    rw [if_pos hc, if_pos (by rw [fsem]; trivial)]

/-- **The world part is exact**: each returned Boolean is the world condition `witnessesOf_spec` needs. -/
theorem worldPart_spec {w : Option Worlds} {k : Nat} {p : Standin n} {S T : List (Fin n)}
    {ℓ b : Nat} {yW nW ne : Bool} (hp : p.loOK = true)
    (hwf : ∀ wd, w = some wd → wd.I.org.H.acyclicCheck = true)
    (h : worldPart w k p S T ℓ b = .ok (yW, nW, ne)) :
    (yW = true ↔ ∃ W, worldOK w k W ∧ Ops.LinkQ W n ℓ S T p.hiN) ∧
      (nW = true ↔ ∃ W, worldOK w k W ∧ ¬ Ops.LinkQ W n ℓ S T p.known) ∧
      (ne = true ↔ ∃ W, worldOK w k W) := by
  have hhi : ∀ e ∈ p.hiN, e ∈ p.hiN := fun e he => he
  have hkn : ∀ e ∈ p.known, e ∈ p.hiN := known_sub_hiN p hp
  let W0 : World := ⟨fun _ => none, fun _ => false, fun _ _ => false⟩
  cases w with
  | none =>
    simp only [worldPart] at h
    split at h
    · rename_i hu
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [worldOK, true_and]
      refine ⟨?_, ?_, iff_of_true trivial ⟨W0, trivial⟩⟩
      · rw [routeB_iff]
        exact ⟨fun hq => ⟨W0, (linkQ_iff_ulinkQ_of_ungated hu hhi).mpr hq⟩,
          fun ⟨W, hq⟩ => (linkQ_iff_ulinkQ_of_ungated hu hhi).mp hq⟩
      · rw [Bool.not_eq_true', routeB_false_iff]
        exact ⟨fun hq => ⟨W0, fun h' => hq ((linkQ_iff_ulinkQ_of_ungated hu hkn).mp h')⟩,
          fun ⟨W, hq⟩ h' => hq ((linkQ_iff_ulinkQ_of_ungated hu hkn).mpr h')⟩
    · cases h
  | some wd =>
    have hac := hwf wd rfl
    simp only [worldPart] at h
    split at h
    · rename_i hu
      split at h
      · rename_i v hv
        have hsem := Inquiry.closureRun_sound wd.I _ _ hac hv
        have hne : v.poss.yes = true ↔ ∃ W, WorldsOf wd.I (wd.cond k) W := by
          have := Inquiry.semanticAnswer_poss_has wd.I ⟨wd.cond k, .tt⟩ .yes
          rw [← hsem] at this
          exact this.trans (possYes_tt_iff wd.I _)
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp only [worldOK]
        refine ⟨?_, ?_, hne⟩
        · rw [Bool.and_eq_true, hne, routeB_iff]
          constructor
          · rintro ⟨⟨W, hW⟩, hq⟩; exact ⟨W, hW, (linkQ_iff_ulinkQ_of_ungated hu hhi).mpr hq⟩
          · rintro ⟨W, hW, hq⟩; exact ⟨⟨W, hW⟩, (linkQ_iff_ulinkQ_of_ungated hu hhi).mp hq⟩
        · rw [Bool.and_eq_true, hne, Bool.not_eq_true', routeB_false_iff]
          constructor
          · rintro ⟨⟨W, hW⟩, hq⟩
            exact ⟨W, hW, fun h' => hq ((linkQ_iff_ulinkQ_of_ungated hu hkn).mp h')⟩
          · rintro ⟨W, hW, hq⟩
            exact ⟨⟨W, hW⟩, fun h' => hq ((linkQ_iff_ulinkQ_of_ungated hu hkn).mpr h')⟩
      · cases h
    · split at h
      · rename_i vh vk hvh hvk
        have sh := Inquiry.closureRun_sound wd.I _ _ hac hvh
        have sk := Inquiry.closureRun_sound wd.I _ _ hac hvk
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have hy := Inquiry.semanticAnswer_poss_has wd.I (worldQ n ℓ S T (wd.cond k) p.hiN) .yes
        have hn := Inquiry.semanticAnswer_poss_has wd.I (worldQ n ℓ S T (wd.cond k) p.known) .no
        have hn' := Inquiry.semanticAnswer_poss_has wd.I (worldQ n ℓ S T (wd.cond k) p.hiN) .no
        rw [← sh] at hy hn'; rw [← sk] at hn
        simp only [Poss.has] at hy hn hn'
        simp only [worldOK]
        refine ⟨hy.trans (worldYes_iff _ _ _ _ _ _ _), hn.trans (worldNo_iff _ _ _ _ _ _ _), ?_⟩
        rw [Bool.or_eq_true, hy, hn', worldsNonempty_iff wd.I n ℓ S T (wd.cond k) p.hiN]
      · cases h

/-! ## The union procedure -/

/-- The outcome of the procedure over a union. -/
inductive UnionOut (n : Nat) where
  | answered (t : Witnesses n)
  | refused (budget : Nat)
  | stopped (stage : String) (alternative : Nat) (allowance : Nat)
  | unsupplied (why : String)
  deriving Repr

/-- Decide the alternatives from position `k` on and join their triples. -/
def unionWitnesses (w : Option Worlds) (S T : List (Fin n)) (ℓ b : Nat) :
    Nat → List (Standin n) → Except (Nat × String) (Witnesses n)
  | _, [] => .ok Witnesses.none'
  | k, p :: ps =>
    if p.loOK then
      match worldPart w k p S T ℓ b with
      | .ok (y, no, ne) =>
        match unionWitnesses w S T ℓ b (k + 1) ps with
        | .ok t => .ok ((witnessesOf p S T y no ne).join t)
        | .error e => .error e
      | .error why => .error (k, why)
    else
      match unionWitnesses w S T ℓ b (k + 1) ps with
      | .ok t => .ok (Witnesses.none'.join t)
      | .error e => .error e

/-- **The procedure over a union** of stand-ins, with at most `budget` alternatives and state
allowance `b` for each world search.  A question with gated edges and no world input is refused as
unsupplied before anything is searched. -/
def askUnion (ps : List (Standin n)) (w : Option Worlds) (budget : Nat) (S T : List (Fin n)) (ℓ b : Nat) :
    UnionOut n :=
  if !gatesSupplied ps w then
    .unsupplied "gated stand-in edges: the gates' meaning (a world input) is not supplied"
  else if budget < ps.length then .refused budget
  else match unionWitnesses w S T ℓ b 0 ps with
    | .ok t => .answered t
    | .error (k, why) => .stopped why k b

/-- The family from position `k` on. -/
def unionFamilyFrom (ps : List (Standin n)) (w : Option Worlds) (k : Nat) :
    Set ((List (Fin n) × List GEdge) × World) :=
  {x | ∃ j p, ps[j]? = some p ∧ x ∈ familyWith p (worldOK w (k + j))}

theorem unionFamilyFrom_cons (p : Standin n) (ps : List (Standin n)) (w : Option Worlds) (k : Nat) :
    unionFamilyFrom (p :: ps) w k = familyWith p (worldOK w k) ∪ unionFamilyFrom ps w (k + 1) := by
  ext x
  simp only [unionFamilyFrom, Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨j, q, hj, hx⟩
    cases j with
    | zero => simp at hj; subst hj; exact Or.inl (by simpa using hx)
    | succ j =>
      right; refine ⟨j, q, by simpa using hj, ?_⟩
      have : k + (j + 1) = k + 1 + j := by omega
      rw [this] at hx; exact hx
  · rintro (hx | ⟨j, q, hj, hx⟩)
    · exact ⟨0, p, rfl, by simpa using hx⟩
    · refine ⟨j + 1, q, by simpa using hj, ?_⟩
      have : k + (j + 1) = k + 1 + j := by omega
      rw [this]; exact hx

theorem unionFamily_eq (ps : List (Standin n)) (w : Option Worlds) : unionFamily ps w = unionFamilyFrom ps w 0 := by
  ext x; simp [unionFamily, unionFamilyFrom]

theorem unionFamilyFrom_nil (w : Option Worlds) (k : Nat) : unionFamilyFrom ([] : List (Standin n)) w k = ∅ := by
  ext x; simp [unionFamilyFrom]

theorem unionWitnesses_spec (w : Option Worlds) (S T : List (Fin n)) (ℓ b : Nat)
    (hwf : ∀ wd, w = some wd → wd.I.org.H.acyclicCheck = true) :
    ∀ (ps : List (Standin n)) (k : Nat) (t : Witnesses n), unionWitnesses w S T ℓ b k ps = .ok t →
      WitnessSpec (unionFamilyFrom ps w k) S T ℓ t
  | [], k, t, h => by
    simp only [unionWitnesses, Except.ok.injEq] at h; subst h
    rw [unionFamilyFrom_nil]; exact witnessSpec_empty
  | p :: ps, k, t, h => by
    rw [unionFamilyFrom_cons]
    simp only [unionWitnesses] at h
    split at h
    · rename_i hok
      split at h
      · rename_i y no ne hw
        split at h
        · rename_i t' ht'
          simp only [Except.ok.injEq] at h; subst h
          obtain ⟨hy, hn, he⟩ := worldPart_spec hok hwf hw
          exact witnessSpec_join (witnessesOf_spec p _ S T ℓ y no ne hy hn he) (unionWitnesses_spec w S T ℓ b hwf ps _ t' ht')
        · cases h
      · cases h
    · rename_i hok
      split at h
      · rename_i t' ht'
        simp only [Except.ok.injEq] at h; subst h
        have hemp : familyWith p (worldOK w k) = ∅ := by
          ext x; simp only [familyWith, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          intro hc _
          rw [family_empty_iff p |>.mpr (by simpa using hok)] at hc; exact hc
        rw [hemp]
        exact witnessSpec_join witnessSpec_empty (unionWitnesses_spec w S T ℓ b hwf ps _ t' ht')
      · cases h

/-- **The procedure is exact**: an answered triple records exactly the possible answers of the
union's family, each with a realized witness completion. -/
theorem askUnion_answered {ps : List (Standin n)} {w : Option Worlds} {budget : Nat}
    {S T : List (Fin n)} {ℓ b : Nat} {t : Witnesses n}
    (hwf : ∀ wd, w = some wd → wd.I.org.H.acyclicCheck = true)
    (h : askUnion ps w budget S T ℓ b = .answered t) : WitnessSpec (unionFamily ps w) S T ℓ t := by
  unfold askUnion at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · rename_i t' ht'
    simp only [UnionOut.answered.injEq] at h; subst h
    rw [unionFamily_eq]; exact unionWitnesses_spec w S T ℓ b hwf ps 0 t' ht'
  · cases h

/-- An answered question has its gates' meaning supplied. -/
theorem askUnion_answered_supplied {ps : List (Standin n)} {w : Option Worlds} {budget : Nat}
    {S T : List (Fin n)} {ℓ b : Nat} {t : Witnesses n} (h : askUnion ps w budget S T ℓ b = .answered t) :
    gatesSupplied ps w = true := by
  unfold askUnion at h
  split at h
  · cases h
  · rename_i hs; simpa using hs

/-- The procedure answers, or stops at the alternative budget, at a world search's allowance, or for
an unsupplied gate meaning; it reports nothing else. -/
theorem askUnion_cases (ps : List (Standin n)) (w : Option Worlds) (budget : Nat) (S T : List (Fin n))
    (ℓ b : Nat) :
    (∃ t, askUnion ps w budget S T ℓ b = .answered t) ∨ askUnion ps w budget S T ℓ b = .refused budget ∨
      (∃ st k, askUnion ps w budget S T ℓ b = .stopped st k b) ∨
      (∃ why, askUnion ps w budget S T ℓ b = .unsupplied why) := by
  unfold askUnion
  split
  · exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))
  split
  · exact Or.inr (Or.inl rfl)
  split
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl⟩))

/-- With a world input, or with ungated edges only, the procedure never reports an unsupplied gate
meaning. -/
theorem askUnion_supplied {ps : List (Standin n)} {w : Option Worlds} {budget : Nat}
    {S T : List (Fin n)} {ℓ b : Nat} (hs : gatesSupplied ps w = true) (why : String) :
    askUnion ps w budget S T ℓ b ≠ .unsupplied why := by
  unfold askUnion
  rw [hs]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split
  · simp
  · split <;> simp

end Cascade.Standin
