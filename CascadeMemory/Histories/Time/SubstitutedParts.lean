import CascadeMemory.Histories.Time.AnsweringHistories
import CascadeMemory.Histories.Time.CoupledSegments
import CascadeMemory.Histories.Time.ReadoutHistories

/-!
# Substituting a part of a coupled system

A part `D` with the readout `π` is coupled to an environment: both take part in each operation (`pairStep`), and a
condition `J` binds the readout of the part and the value of the environment at every instant.  `Shows` says which
readouts a system can show from a value along a log.

* What the environment can do beside the part depends on the readouts that the part can show, and on nothing else
  (`shows_couple_iff`).  So a part can be put in the place of another, in every environment, without removing a course
  of the environment exactly when it can show all readouts that the other can (`shows_le_iff_in_couplings`).
* If the segments and the steps of a part lift along its readout, the part can be replaced by the system of its readouts
  (`shows_iff_image`, `shows_couple_image_iff`).
-/

set_option autoImplicit false

namespace Cascade.Histories.Time

universe u v v' k w

/-- From `x` at `a`, some behaviours that follow the log `l` up to `c` have the readouts `q` in every gap. -/
def Shows {T : Type u} {V : Type v} {K : Type k} {O : Type w} [LE T] (D : SegmentLaw T V) (Ev : O → V → V → Prop)
    (π : V → K) (c a : T) (l : List (T × O)) (x : V) (q : ℕ → T → K) : Prop :=
  ∃ p, Follows D Ev c a l p ∧ p 0 a = x ∧ ∀ n t, InGap c a l n t → π (p n t) = q n t

variable {T : Type u} {V : Type v} {W : Type v'} {K : Type k} {O : Type w} [LinearOrder T] {c a : T}
  {l : List (T × O)}

theorem follows_couple_iff {U : Type*} {D : SegmentLaw T V} {F : SegmentLaw T U} {Ev : O → V → V → Prop}
    {Ef : O → U → U → Prop} {C : V → U → Prop} : ∀ {a : T} {l : List (T × O)} {p : ℕ → T → V × U},
    Follows (D.couple F C) (fun o => pairStep (D.couple F C).Φ (Ev o) (Ef o)) c a l p ↔
      Follows D Ev c a l (fun n t => (p n t).1) ∧ Follows F Ef c a l (fun n t => (p n t).2) ∧
        ∀ n t, InGap c a l n t → C (p n t).1 (p n t).2
  | a, [], p => by
    constructor
    · rintro ⟨h, ⟨h1, h2⟩, h3⟩
      exact ⟨⟨h, h1⟩, ⟨h, h2⟩, fun | 0, t, ht => h3 t ht.1 ht.2⟩
    · rintro ⟨⟨h, h1⟩, ⟨-, h2⟩, h3⟩
      exact ⟨h, ⟨h1, h2⟩, fun t t1 t2 => h3 0 t ⟨t1, t2⟩⟩
  | a, e :: l, p => by
    constructor
    · rintro ⟨h, ⟨⟨h1, h2⟩, h3⟩, h4, h5⟩
      obtain ⟨i1, i2, i3⟩ := follows_couple_iff.1 h5
      exact ⟨⟨h, h1, h4.1, i1⟩, ⟨h, h2, h4.2.1, i2⟩, fun | 0, t, ht => h3 t ht.1 ht.2 | n + 1, t, ht => i3 n t ht⟩
    · rintro ⟨⟨h, h1, h4, i1⟩, ⟨-, h2, h5, i2⟩, h3⟩
      have i := (follows_couple_iff (D := D) (F := F) (C := C) (p := fun n => p (n + 1))).2
        ⟨i1, i2, fun n t ht => h3 (n + 1) t ht⟩
      have hp : (D.couple F C).L.Adm a e.1 (p 0) := ⟨⟨h1, h2⟩, fun t t1 t2 => h3 0 t ⟨t1, t2⟩⟩
      exact ⟨h, hp, ⟨h4, h5, (D.couple F C).formed hp _ h le_rfl, i.formed i.start_mem⟩, i⟩

/-- Every value is formed and every behaviour admitted. -/
def anyBehaviour (T : Type u) (U : Type*) [LinearOrder T] : SegmentLaw T U where
  L := .always fun _ => True
  Φ _ := True
  formed _ _ _ _ := trivial
  unit _ _ _ _ _ _ := trivial

theorem Follows.anyBehaviour {U : Type*} {D : SegmentLaw T V} {Ev : O → V → V → Prop} : ∀ {a : T} {l : List (T × O)}
    {p : ℕ → T → V} {q : ℕ → T → U}, Follows D Ev c a l p → Follows (anyBehaviour T U) (fun _ _ _ => True) c a l q
  | _, [], _, _, h => ⟨h.1, fun _ _ _ => trivial⟩
  | _, _ :: _, _, _, h => ⟨h.1, fun _ _ _ => trivial, trivial, h.2.2.2.anyBehaviour⟩

section Environment
variable {D : SegmentLaw T V} {Ev : O → V → V → Prop} {π : V → K} {U : Type*} {F : SegmentLaw T U}
  {Ef : O → U → U → Prop} {J : K → U → Prop}

theorem shows_couple_iff {x : V} {u : U} {r : ℕ → T → U} :
    let P := D.couple F fun v u => J (π v) u
    Shows P (fun o => pairStep P.Φ (Ev o) (Ef o)) Prod.snd c a l (x, u) r ↔
      ∃ q, Shows D Ev π c a l x q ∧ Shows F Ef id c a l u r ∧ ∀ n t, InGap c a l n t → J (q n t) (r n t) := by
  constructor
  · rintro ⟨p, h, h0, hr⟩
    obtain ⟨h1, h2, h3⟩ := follows_couple_iff.1 h
    exact ⟨fun n t => π (p n t).1, ⟨_, h1, congrArg Prod.fst h0, fun _ _ _ => rfl⟩, ⟨_, h2, congrArg Prod.snd h0, hr⟩,
      fun n t ht => hr n t ht ▸ h3 n t ht⟩
  · rintro ⟨q, ⟨p, h1, rfl, hq⟩, ⟨s, h2, rfl, hr⟩, hJ⟩
    refine ⟨fun n t => (p n t, s n t), follows_couple_iff.2 ⟨h1, h2, fun n t ht => ?_⟩, rfl, hr⟩
    dsimp only
    rw [hq n t ht, show s n t = r n t from hr n t ht]
    exact hJ n t ht

theorem shows_le_iff_in_couplings {E : SegmentLaw T W} {Ev' : O → W → W → Prop} {ρ : W → K} {x : V} {w : W} :
    (∀ c a l q, Shows D Ev π c a l x q → Shows E Ev' ρ c a l w q) ↔
      ∀ (U : Type k) (F : SegmentLaw T U) (Ef : O → U → U → Prop) (J : K → U → Prop) c a l u r,
        Shows (D.couple F fun v u => J (π v) u)
            (fun o => pairStep (D.couple F fun v u => J (π v) u).Φ (Ev o) (Ef o)) Prod.snd c a l (x, u) r →
          Shows (E.couple F fun v u => J (ρ v) u)
            (fun o => pairStep (E.couple F fun v u => J (ρ v) u).Φ (Ev' o) (Ef o)) Prod.snd c a l (w, u) r := by
  constructor
  · intro H U F Ef J c a l u r h
    obtain ⟨q, h1, h2⟩ := shows_couple_iff.1 h
    exact shows_couple_iff.2 ⟨q, H c a l q h1, h2⟩
  · intro H c a l q h
    -- the environment records the readouts
    obtain ⟨q', ⟨p, h1, h2, h3⟩, -, h4⟩ := shows_couple_iff.1 (H K (anyBehaviour T K) (fun _ _ _ => True) (· = ·)
      c a l (q 0 a) q (shows_couple_iff.2
        ⟨q, h, ⟨q, h.choose_spec.1.anyBehaviour, rfl, fun _ _ _ => rfl⟩, fun _ _ _ => rfl⟩))
    exact ⟨p, h1, h2, fun n t ht => (h3 n t ht).trans (h4 n t ht)⟩

end Environment

section Image
variable {D : SegmentLaw T V} {Ev : O → V → V → Prop} {π : V → K}

theorem Follows.image (hs : SegLifts D.Φ D.L.Adm π) : ∀ {a : T} {l : List (T × O)} {p : ℕ → T → V} {q : ℕ → T → K},
    Follows D Ev c a l p → (∀ n t, InGap c a l n t → π (p n t) = q n t) →
      Follows (D.image π hs) (fun o => Relation.Map (Ev o) π π) c a l q
  | _, [], p, _, h, hq => ⟨h.1, p 0, h.2, fun t h1 h2 => hq 0 t ⟨h1, h2⟩⟩
  | _, _ :: _, p, _, h, hq => ⟨h.1, ⟨p 0, h.2.1, fun t h1 h2 => hq 0 t ⟨h1, h2⟩⟩,
      ⟨_, _, h.2.2.1, hq 0 _ ⟨h.1, le_rfl⟩, hq 1 _ h.2.2.2.start_mem⟩,
      Follows.image hs h.2.2.2 fun n t ht => hq (n + 1) t ht⟩

theorem shows_iff_image (hs : SegLifts D.Φ D.L.Adm π) (hE : ∀ o, StepLifts D.Φ (Ev o) π) {x : V} (hx : D.Φ x)
    {q : ℕ → T → K} :
    Shows D Ev π c a l x q ↔ Shows (D.image π hs) (fun o => Relation.Map (Ev o) π π) id c a l (π x) q := by
  constructor
  · rintro ⟨p, h, rfl, hq⟩
    exact ⟨_, h.image hs fun _ _ _ => rfl, rfl, hq⟩
  · rintro ⟨q', h, h0, hq⟩
    obtain ⟨p, h3, h4, h5⟩ :=
      h.exists_answer (image_segAnswers hs) (fun o => map_stepAnswers (hE o)) hx h0.symm
    exact ⟨p, h3, h4, fun n t ht => (h5 n t ht).trans (hq n t ht)⟩

theorem shows_couple_image_iff (hs : SegLifts D.Φ D.L.Adm π) (hE : ∀ o, StepLifts D.Φ (Ev o) π) {U : Type*}
    {F : SegmentLaw T U} {Ef : O → U → U → Prop} {J : K → U → Prop} {x : V} (hx : D.Φ x) {u : U} {r : ℕ → T → U} :
    let P := D.couple F fun v u => J (π v) u
    let Q := (D.image π hs).couple F J
    Shows P (fun o => pairStep P.Φ (Ev o) (Ef o)) Prod.snd c a l (x, u) r ↔
      Shows Q (fun o => pairStep Q.Φ (Relation.Map (Ev o) π π) (Ef o)) Prod.snd c a l (π x, u) r := by
  refine shows_couple_iff.trans (Iff.trans ?_ (shows_couple_iff (π := id)).symm)
  simp only [shows_iff_image hs hE hx]

end Image

end Cascade.Histories.Time
