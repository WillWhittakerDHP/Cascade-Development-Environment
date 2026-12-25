import CascadeMemory.Excursion.WalkLifting.CoarseWalks
import CascadeMemory.Organization.Correspondence.ClosureLaw
import CascadeMemory.Organization.Correspondence.RealizedWords
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.Forall2
import Mathlib.Tactic.TFAE

/-!
# Label walks realized by one walk of bearers

Bearers carry labels by `I`, and `R` is a step relation on the bearers.  A list of labels is `RealizedWords.Realized`
when one walk of bearers has at each position a bearer with the label there.  Consecutive labels of a realized list are
related by the transport `transR I R`; the incidence is `WalkExact` when conversely every walk of transported steps is
realized, that is, when it lifts words and every label has a bearer (`walkExact_iff_liftsWords`).

* A map `π` keeps part of a bearer, and `Forget π J` is the incidence left on the image.  If the steps depend only on
  the images, both incidences have the same transported steps and realize the same lists (`transR_pull`,
  `realized_pull_iff`), so one is exact iff the other is (`walkExact_pull_iff`).
* For the graph of a map, `WalkExact` is `WalksLift` for that map (`walkExact_graph`).  Hence it always says that walks
  lift along the label map of the pairs of a bearer and one of its labels (`walkExact_iff_walksLift`), so over finite
  carriers `Excursion.WalkLifting.walksLift_iff_bounded` decides it.
* `WalkExact` is unchanged by reversing the steps (`walkExact_swap`).  Given a bearer for each label, it is enough that
  every bearer entered by a step from a labelled bearer takes every transported step out of its labels
  (`walkExact_of_entered`), as under the back condition (`walkExact_of_cback`); so is the reversed condition, on the
  bearers that a step leaves.
* An incidence is exact for every step relation iff each label has exactly one bearer (`walkExact_forall_iff`).
  A step relation is exact for every incidence that gives each label a bearer iff `w → a` and `v → b` imply `a → b` or
  `w → v`; three labels are enough to test this (`redirect_tfae`).
* Along two incidences in turn, exactness composes, and the composite gives it to the second incidence
  (`walkExact_comp`, `walkExact_snd_of_comp`), not to the first (`Limits.composite_not_determines`).
* Some list of length at least two from one label to another is realized exactly when the transport of the closure of
  `Rc I R` relates the first label to the second (`exists_realized_iff`).  So `WalkExact` implies closure
  exactness (`tc_exact_of_walkExact`), and is stronger (`tc_exact_not_walkExact`).
* A nonempty list whose steps all go from every bearer to some bearer is realized if its first label has a bearer
  (`realized_of_forall_exists`).  A list whose steps all go from some bearer to every bearer is realized if its last
  label, if any, has a bearer (`realized_of_exists_forall`).
* If the steps are given by edges, a walk is the list of targets of a chain of edges (`isChain_iff_edges`).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 1000

namespace Cascade.Organization.Correspondence.WalkRealization
open _root_.Organization.Correspondence Relation ClosureLaw RealizedWords Cascade.Relational Excursion.WalkLifting

variable {X G H : Type} {I : X → G → Prop} {R : X → X → Prop}

/-- Every walk of transported steps is realized.  Lists of length one count, so every label has a bearer. -/
def WalkExact (I : X → G → Prop) (R : X → X → Prop) : Prop :=
  ∀ gs : List G, gs.IsChain (transR I R) → Realized I R gs

theorem walkExact_iff_liftsWords : WalkExact I R ↔ (∀ g, ∃ x, I x g) ∧ LiftsWords I R := by
  refine ⟨fun h => ⟨fun a => ?_, fun w _ => h w⟩, fun ⟨h1, h2⟩ w hw => ?_⟩
  · obtain ⟨_, hp, -⟩ := h [a] (.singleton a)
    cases hp with
    | cons hx _ => exact ⟨_, hx⟩
  · match w, hw with
    | [], _ => exact ⟨[], .nil, .nil⟩
    | [a], _ => exact let ⟨x, hx⟩ := h1 a; ⟨[x], .cons hx .nil, .singleton x⟩
    | _ :: _ :: _, hw => exact h2 _ (by simp) hw

/-- A walk that goes on from the bearer `x` through bearers with the labels of the list. -/
def Continues (I : X → G → Prop) (R : X → X → Prop) (x : X) (gs : List G) : Prop :=
  ∃ xs : List X, List.Forall₂ I xs gs ∧ (x :: xs).IsChain R

theorem continues_nil (x : X) : Continues I R x [] := ⟨[], .nil, .singleton x⟩

theorem continues_cons {x : X} {g : G} {t : List G} :
    Continues I R x (g :: t) ↔ ∃ y, R x y ∧ I y g ∧ Continues I R y t := by
  constructor
  · rintro ⟨_, _ | ⟨hy, ht⟩, hc⟩
    obtain ⟨hxy, hc⟩ := List.isChain_cons_cons.1 hc
    exact ⟨_, hxy, hy, _, ht, hc⟩
  · rintro ⟨y, hxy, hy, xs, ht, hc⟩
    exact ⟨y :: xs, .cons hy ht, List.isChain_cons_cons.2 ⟨hxy, hc⟩⟩

theorem realized_nil : Realized I R [] := ⟨[], .nil, .nil⟩

theorem realized_cons {g : G} {t : List G} : Realized I R (g :: t) ↔ ∃ x, I x g ∧ Continues I R x t := by
  constructor
  · rintro ⟨_, _ | ⟨hx, ht⟩, hc⟩
    exact ⟨_, hx, _, ht, hc⟩
  · rintro ⟨x, hx, xs, ht, hc⟩
    exact ⟨x :: xs, .cons hx ht, hc⟩

theorem realized_triple {a b c : G} :
    Realized I R [a, b, c] ↔ ∃ x y z, I x a ∧ I y b ∧ I z c ∧ R x y ∧ R y z := by
  simp only [realized_cons, continues_cons]
  exact ⟨fun ⟨x, hx, y, hxy, hy, z, hyz, hz, _⟩ => ⟨x, y, z, hx, hy, hz, hxy, hyz⟩,
    fun ⟨x, y, z, hx, hy, hz, hxy, hyz⟩ => ⟨x, hx, y, hxy, hy, z, hyz, hz, continues_nil z⟩⟩

theorem exists_bearer_of_walkExact (h : WalkExact I R) (g : G) : ∃ x, I x g :=
  let ⟨x, hx, _⟩ := realized_cons.1 (h [g] (.singleton g)); ⟨x, hx⟩

/-! ## Steps that depend only on the image -/

section Pull
variable {P X O : Type} {π : P → X} {J : P → O → Prop} {T : X → X → Prop}

/-- The labels that a value of `π` has at some position over it. -/
def Forget (π : P → X) (J : P → O → Prop) (x : X) (o : O) : Prop := ∃ p, π p = x ∧ J p o

theorem transR_pull : transR J (pull π T) = transR (Forget π J) T := by
  funext o o'
  exact propext ⟨fun ⟨p, q, hp, hq, s⟩ => ⟨π p, π q, ⟨p, rfl, hp⟩, ⟨q, rfl, hq⟩, s⟩,
    fun ⟨_, _, ⟨p, hp, hpo⟩, ⟨q, hq, hqo⟩, s⟩ => ⟨p, q, hpo, hqo, by subst hp hq; exact s⟩⟩

theorem realized_pull_iff {os : List O} : Realized J (pull π T) os ↔ Realized (Forget π J) T os := by
  constructor
  · rintro ⟨ps, h, hc⟩
    exact ⟨ps.map π, List.forall₂_map_left_iff.2 (h.imp fun p _ h => ⟨p, rfl, h⟩), (List.isChain_map (R := T) π).2 hc⟩
  · rintro ⟨xs, h, hc⟩
    suffices ∃ ps : List P, ps.map π = xs ∧ List.Forall₂ J ps os by
      obtain ⟨ps, rfl, hp⟩ := this
      exact ⟨ps, hp, (List.isChain_map (R := T) π).1 hc⟩
    clear hc
    induction h with
    | nil => exact ⟨[], rfl, .nil⟩
    | cons h _ ih =>
      obtain ⟨p, rfl, hp⟩ := h
      obtain ⟨ps, rfl, hps⟩ := ih
      exact ⟨p :: ps, rfl, .cons hp hps⟩

theorem walkExact_pull_iff : WalkExact J (pull π T) ↔ WalkExact (Forget π J) T := by
  simp only [WalkExact, transR_pull, realized_pull_iff]

end Pull

/-! ## Lifting along the label map -/

theorem realized_graph {f : X → G} {gs : List G} :
    Realized (fun x g => f x = g) R gs ↔ ∃ xs : List X, xs.map f = gs ∧ xs.IsChain R :=
  exists_congr fun xs => and_congr_left fun _ => by
    rw [← List.forall₂_map_left_iff (R := Eq), List.forall₂_eq_eq_eq]

theorem walkExact_graph {f : X → G} : WalkExact (fun x g => f x = g) R ↔ WalksLift f R := by
  simp only [WalkExact, WalksLift, realized_graph, transR_graph_eq]

/-- The labelled bearers: pairs of a bearer and one of its labels. -/
abbrev Labelled (I : X → G → Prop) : Type := {p : X × G // I p.1 p.2}

theorem forget_labelled (I : X → G → Prop) :
    Forget (fun p : Labelled I => p.1.1) (fun p g => p.1.2 = g) = I := by
  ext x g
  exact ⟨fun ⟨p, h1, h2⟩ => h1 ▸ h2 ▸ p.2, fun h => ⟨⟨(x, g), h⟩, rfl, rfl⟩⟩

theorem transR_eq_push (I : X → G → Prop) (R : X → X → Prop) :
    transR I R = push (fun p : Labelled I => p.1.2) (pull (fun p : Labelled I => p.1.1) R) := by
  rw [← transR_graph_eq, transR_pull, forget_labelled]

theorem realized_iff_labelled {gs : List G} : Realized I R gs ↔
    ∃ m : List (Labelled I), m.map (fun p => p.1.2) = gs ∧ m.IsChain (pull (fun p => p.1.1) R) := by
  rw [← realized_graph, realized_pull_iff, forget_labelled]

theorem walkExact_iff_walksLift :
    WalkExact I R ↔ WalksLift (fun p : Labelled I => p.1.2) (pull (fun p => p.1.1) R) := by
  rw [← walkExact_graph, walkExact_pull_iff, forget_labelled]

/-! ## Reversal and local conditions -/

theorem walkExact_swap : WalkExact I (Function.swap R) ↔ WalkExact I R :=
  walkExact_iff_walksLift.trans (walksLift_swap.trans walkExact_iff_walksLift.symm)

theorem walkExact_of_entered (hI : ∀ g, ∃ x, I x g)
    (h : ∀ w x f g k, I w f → R w x → I x g → transR I R g k → ∃ y, R x y ∧ I y k) : WalkExact I R := by
  refine walkExact_iff_walksLift.2 (walksLift_of_back_at_targets (fun g => ?_) fun w a b c hwa hab hbc => ?_)
  · obtain ⟨x, hx⟩ := hI g
    exact ⟨⟨(x, g), hx⟩, rfl⟩
  · obtain ⟨y, hy, hk⟩ := h w.1.1 a.1.1 w.1.2 a.1.2 c.1.2 w.2 hwa a.2 ⟨b.1.1, c.1.1, hab ▸ b.2, c.2, hbc⟩
    exact ⟨⟨(y, c.1.2), hk⟩, rfl, hy⟩

theorem walkExact_of_cback (hI : ∀ g, ∃ x, I x g) (h : CBack I R) : WalkExact I R :=
  walkExact_of_entered hI fun _ x _ g k _ _ hx ⟨a, c, ha, hc, hac⟩ => h x a c k ⟨g, hx, ha⟩ hac hc

/-! ## Exactness for every step relation and for every incidence -/

theorem walkExact_forall_iff : (∀ R : X → X → Prop, WalkExact I R) ↔ ∀ g, ∃! x, I x g := by
  constructor
  · intro H g
    obtain ⟨x, hx⟩ := exists_bearer_of_walkExact (H fun _ _ => False) g
    refine ⟨x, hx, fun y hy => ?_⟩
    have hs : transR I (fun a b => a = x ∧ b = y) g g := ⟨x, y, hx, hy, rfl, rfl⟩
    obtain ⟨a, b, c, -, -, -, ⟨-, hb⟩, hb', -⟩ :=
      realized_triple.1 (H _ [g, g, g] (.cons_cons hs (.cons_cons hs (.singleton g))))
    exact hb.symm.trans hb'
  · intro h R
    refine walkExact_of_entered (fun g => (h g).exists) fun _ x _ g k _ _ hx ⟨a, c, ha, hc, hac⟩ => ?_
    exact ⟨c, (h g).unique ha hx ▸ hac, hc⟩

theorem walkExact_of_redirect (hR : ∀ w a v b, R w a → R v b → R a b ∨ R w v) (hI : ∀ g, ∃ x, I x g) :
    WalkExact I R := by
  have key : ∀ (t : List G) (g : G) (w x : X), R w x → I x g → (g :: t).IsChain (transR I R) →
      Continues I R w (g :: t) := by
    intro t
    induction t with
    | nil => exact fun g w x hwx hx _ => continues_cons.2 ⟨x, hwx, hx, continues_nil x⟩
    | cons k t ih =>
      intro g w x hwx hx hc
      obtain ⟨⟨v, b, hv, hb, hvb⟩, hc⟩ := List.isChain_cons_cons.1 hc
      obtain h | h := hR w x v b hwx hvb
      · exact continues_cons.2 ⟨x, hwx, hx, ih k x b h hb hc⟩
      · exact continues_cons.2 ⟨v, h, hv, ih k v b hvb hb hc⟩
  rintro (_ | ⟨g, _ | ⟨k, t⟩⟩) hc
  · exact realized_nil
  · exact realized_cons.2 ((hI g).imp fun x hx => ⟨hx, continues_nil x⟩)
  · obtain ⟨⟨a, b, ha, hb, hab⟩, hc⟩ := List.isChain_cons_cons.1 hc
    exact realized_cons.2 ⟨a, ha, key t k a b hab hb hc⟩

theorem redirect_tfae (R : X → X → Prop) :
    [∀ w a v b, R w a → R v b → R a b ∨ R w v,
      ∀ (G : Type) (I : X → G → Prop), (∀ g, ∃ x, I x g) → WalkExact I R,
      ∀ I : X → Fin 3 → Prop, (∀ g, ∃ x, I x g) → WalkExact I R].TFAE := by
  tfae_have 1 → 2 := fun h _ _ hI => walkExact_of_redirect h hI
  tfae_have 2 → 3 := fun h => h (Fin 3)
  tfae_have 3 → 1 := fun h w a v b hwa hvb => by
    let I : X → Fin 3 → Prop := fun x k => (k = 0 ∧ x = w) ∨ (k = 1 ∧ (x = a ∨ x = v)) ∨ (k = 2 ∧ x = b)
    have hI : ∀ k, ∃ x, I x k := fun k => by fin_cases k; exacts [⟨w, by simp [I]⟩, ⟨a, by simp [I]⟩, ⟨b, by simp [I]⟩]
    have h1 : transR I R 0 1 := ⟨w, a, by simp [I], by simp [I], hwa⟩
    have h2 : transR I R 1 2 := ⟨v, b, by simp [I], by simp [I], hvb⟩
    obtain ⟨x, y, z, hx, hy, hz, hxy, hyz⟩ :=
      realized_triple.1 (h I hI [0, 1, 2] (.cons_cons h1 (.cons_cons h2 (.singleton _))))
    obtain rfl : x = w := by simpa [I] using hx
    obtain rfl : z = b := by simpa [I] using hz
    obtain rfl | rfl : y = a ∨ y = v := by simpa [I] using hy
    exacts [.inl hyz, .inr hxy]
  tfae_finish

/-! ## Two incidences in turn -/

theorem walkExact_comp {J : G → H → Prop} (h1 : WalkExact I R) (h2 : WalkExact J (transR I R)) :
    WalkExact (Relation.Comp I J) R := by
  rw [walkExact_iff_liftsWords] at h1 h2 ⊢
  exact ⟨fun k => let ⟨g, hg⟩ := h2.1 k; let ⟨x, hx⟩ := h1.1 g; ⟨x, g, hx, hg⟩, liftsWords_comp h1.2 h2.2⟩

theorem walkExact_snd_of_comp {J : G → H → Prop} (h : WalkExact (Relation.Comp I J) R) :
    WalkExact J (transR I R) := by
  rw [walkExact_iff_liftsWords] at h ⊢
  exact ⟨fun k => let ⟨_, g, _, hg⟩ := h.1 k; ⟨g, hg⟩, h.2.second⟩

/-! ## The ends of realized lists -/

theorem exists_realized_iff {g k : G} :
    (∃ t, Realized I R (g :: (t ++ [k]))) ↔ transR I (TransGen (Rc I R)) g k := by
  constructor
  · rintro ⟨t, h⟩
    obtain ⟨x, hx, h⟩ := realized_cons.1 h
    suffices ∀ (t : List G) (x : X), Continues I R x (t ++ [k]) → ∃ y, I y k ∧ TransGen (Rc I R) x y from
      let ⟨y, hy, r⟩ := this t x h; ⟨x, y, hx, hy, r⟩
    clear h hx
    intro t
    induction t with
    | nil =>
      intro x h
      obtain ⟨y, r, hy, -⟩ := continues_cons.1 h
      exact ⟨y, hy, .single ⟨r, k, hy⟩⟩
    | cons l t ih =>
      intro x h
      obtain ⟨y, r, hy, h⟩ := continues_cons.1 h
      obtain ⟨z, hz, r'⟩ := ih y h
      exact ⟨z, hz, .head ⟨r, l, hy⟩ r'⟩
  · rintro ⟨x, y, hx, hy, r⟩
    suffices ∃ t, Continues I R x (t ++ [k]) from this.imp fun t h => realized_cons.2 ⟨x, hx, h⟩
    clear hx
    induction r using TransGen.head_induction_on with
    | single r => exact ⟨[], continues_cons.2 ⟨y, r.1, hy, continues_nil y⟩⟩
    | head r _ ih =>
      obtain ⟨⟨r, l, hl⟩, t, h⟩ := And.intro r ih
      exact ⟨l :: t, continues_cons.2 ⟨_, r, hl, h⟩⟩

theorem tc_exact_of_walkExact (h : WalkExact I R) {g k : G} (r : TransGen (transR I R) g k) :
    transR I (TransGen (Rc I R)) g k := by
  suffices ∃ t : List G, (g :: (t ++ [k])).IsChain (transR I R) from
    exists_realized_iff.1 (this.imp fun t ht => h _ ht)
  induction r using TransGen.head_induction_on with
  | single r => exact ⟨[], .cons_cons r (.singleton k)⟩
  | @head a b r _ ih => exact ih.elim fun t ht => ⟨b :: t, .cons_cons r ht⟩

theorem tc_exact_not_walkExact :
    let I : Fin 2 → Unit → Prop := fun _ _ => True
    let R : Fin 2 → Fin 2 → Prop := fun x y => x = 0 ∧ y = 1
    (∀ g k, TransGen (transR I R) g k → transR I (TransGen (Rc I R)) g k) ∧ ¬ WalkExact I R := by
  intro I R
  refine ⟨fun _ _ _ => ⟨0, 1, trivial, trivial, .single ⟨⟨rfl, rfl⟩, (), trivial⟩⟩, fun h => ?_⟩
  have hs : transR I R () () := ⟨0, 1, trivial, trivial, rfl, rfl⟩
  obtain ⟨x, y, z, -, -, -, ⟨-, hy⟩, hy', -⟩ :=
    realized_triple.1 (h [(), (), ()] (.cons_cons hs (.cons_cons hs (.singleton _))))
  exact absurd (hy.symm.trans hy') (by decide)

/-! ## Walks of quantified steps -/

theorem continues_of_forall_exists {x : X} {g : G} {t : List G} (hx : I x g)
    (h : (g :: t).IsChain fun g k => ∀ x, I x g → ∃ y, I y k ∧ R x y) : Continues I R x t := by
  induction t generalizing x g with
  | nil => exact continues_nil x
  | cons k t ih =>
    obtain ⟨hs, h⟩ := List.isChain_cons_cons.1 h
    obtain ⟨y, hy, hxy⟩ := hs x hx
    exact continues_cons.2 ⟨y, hxy, hy, ih hy h⟩

theorem realized_of_forall_exists {g : G} {t : List G} (hg : ∃ x, I x g)
    (h : (g :: t).IsChain fun g k => ∀ x, I x g → ∃ y, I y k ∧ R x y) : Realized I R (g :: t) :=
  realized_cons.2 (hg.imp fun _ hx => ⟨hx, continues_of_forall_exists hx h⟩)

theorem realized_of_exists_forall {gs : List G} (hg : ∀ g ∈ gs.getLast?, ∃ x, I x g)
    (h : gs.IsChain fun g k => ∃ x, I x g ∧ ∀ y, I y k → R x y) : Realized I R gs := by
  induction gs with
  | nil => exact realized_nil
  | cons g t ih =>
    cases t with
    | nil => exact realized_cons.2 ((hg g rfl).imp fun x hx => ⟨hx, continues_nil x⟩)
    | cons k t =>
      obtain ⟨⟨x, hx, hs⟩, h⟩ := List.isChain_cons_cons.1 h
      obtain ⟨y, hy, h⟩ := realized_cons.1 (ih (by simpa using hg) h)
      exact realized_cons.2 ⟨x, hx, continues_cons.2 ⟨y, hs y hy, hy, h⟩⟩

theorem isChain_iff_edges {E : Type} {src tgt : E → X} {x : X} {l : List X} :
    (x :: l).IsChain (fun x y => ∃ e, src e = x ∧ tgt e = y) ↔
      ∃ es : List E, es.map tgt = l ∧ es.IsChain (fun e e' => tgt e = src e') ∧ ∀ e ∈ es.head?, src e = x := by
  induction l generalizing x with
  | nil => exact ⟨fun _ => ⟨[], rfl, .nil, by simp⟩, fun _ => .singleton x⟩
  | cons y l ih =>
    rw [List.isChain_cons_cons, ih]
    constructor
    · rintro ⟨⟨e, rfl, rfl⟩, es, rfl, hc, hh⟩
      exact ⟨e :: es, rfl, List.isChain_cons.2 ⟨fun e' he' => (hh e' he').symm, hc⟩, by simp⟩
    · rintro ⟨_ | ⟨e, es⟩, he, hc, hh⟩
      · simp at he
      obtain ⟨rfl, rfl⟩ := List.cons.inj he
      obtain ⟨h1, h2⟩ := List.isChain_cons.1 hc
      exact ⟨⟨e, hh e rfl, rfl⟩, es, rfl, h2, fun e' he' => (h1 e' he').symm⟩

end Cascade.Organization.Correspondence.WalkRealization
