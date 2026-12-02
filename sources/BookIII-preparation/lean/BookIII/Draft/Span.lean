import ASIMath.Interface

/-!
# BookIII.Span — joining through a middle that is known only by a key (core Lean only)

Book III first draft, NEW statements (not declarations of the source).  Elaborated with Lean 4.35.0, no Mathlib,
against the unchanged core-only source modules `ASIMath.Interval`, `ASIMath.Run`, `ASIMath.Assembly`,
`ASIMath.Interface` (copied byte for byte into `source_excerpt/`).

## The operation

Two families of occurrences `O₁`, `O₂`, each with a *middle* in `X` (`x₁`, `x₂`), a key `k : X → K` on middles,
and outer readings `f : O₁ → P`, `g : O₂ → Q`.

* `Joint`   — the pairs `(f o₁, g o₂)` whose middles are EQUAL (one shared middle);
* `Rejoin`  — the pairs `(f o₁, g o₂)` whose middles have EQUAL KEYS (two middles, possibly different);
* `KJoint`, `KRejoin` — the same with the common key value reported.

`joint_le_rejoin` always.  `rejoin_le_joint_iff`: the converse holds exactly under `MixClosed`;
`krejoin_le_kjoint_iff`: with the key reported, exactly under `KMixClosed`.  `KMixClosed → MixClosed`, not
conversely (Cascade `ParityAttributes.noSpurious_does_not_imply_keyedNoSpurious` is an instance, by
`mixClosed_id_iff` / `kMixClosed_id_iff` below).

## Four uses, each proved to be this operation

1. Book I 8.1–8.3 (Cascade `Reconstruction.MixingClosed`, `KeyedMixingClosed`): one occurrence set, identity
   middles.  `mixClosed_id_iff`, `kMixClosed_id_iff`.
2. Book II 6.4/6.10 (push-forward of a composite against composite of push-forwards): `push_comp_iff_joint`,
   `comp_push_iff_rejoin`.
3. Generalization09 (junction known by its key): `kMixClosed_junction_iff` (the joint readout, G01
   `CommonWitness` for every supplied value) and `mixClosed_junction_iff` (G09 `OutWitness`).
4. `ASIMath.Interface` (composition of boundary runs): `bRun_iff_joint`, `bRun_comp_iff_rejoin`,
   `kMixClosed_of_contSufficient`.

Definitions restated from Mathlib-dependent sources (`CommonWitness`, `OutWitness`, `MixingClosed`,
`KeyedMixingClosed`) are restated with `Set` membership unfolded to predicate application; the restatements are
marked RESTATED and carry the source locator.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BookIII.Span

universe u v w x y z

section Generic
variable {O₁ : Type u} {O₂ : Type v} {X : Type w} {K : Type x} {P : Type y} {Q : Type z}

/-- One shared middle. -/
def Joint (x₁ : O₁ → X) (x₂ : O₂ → X) (f : O₁ → P) (g : O₂ → Q) (p : P) (q : Q) : Prop :=
  ∃ o₁ o₂, x₁ o₁ = x₂ o₂ ∧ f o₁ = p ∧ g o₂ = q

/-- Two middles with one key. -/
def Rejoin (k : X → K) (x₁ : O₁ → X) (x₂ : O₂ → X) (f : O₁ → P) (g : O₂ → Q) (p : P) (q : Q) : Prop :=
  ∃ o₁ o₂, k (x₁ o₁) = k (x₂ o₂) ∧ f o₁ = p ∧ g o₂ = q

/-- One shared middle, with its key reported. -/
def KJoint (k : X → K) (x₁ : O₁ → X) (x₂ : O₂ → X) (f : O₁ → P) (g : O₂ → Q) (c : K) (p : P) (q : Q) : Prop :=
  ∃ o₁ o₂, x₁ o₁ = x₂ o₂ ∧ k (x₁ o₁) = c ∧ f o₁ = p ∧ g o₂ = q

/-- Two middles at the reported key. -/
def KRejoin (k : X → K) (x₁ : O₁ → X) (x₂ : O₂ → X) (f : O₁ → P) (g : O₂ → Q) (c : K) (p : P) (q : Q) : Prop :=
  ∃ o₁ o₂, k (x₁ o₁) = c ∧ k (x₂ o₂) = c ∧ f o₁ = p ∧ g o₂ = q

/-- Every same-key pair is matched by a pair with one middle and the same outer readings. -/
def MixClosed (k : X → K) (x₁ : O₁ → X) (x₂ : O₂ → X) (f : O₁ → P) (g : O₂ → Q) : Prop :=
  ∀ o₁ o₂, k (x₁ o₁) = k (x₂ o₂) → ∃ o₁' o₂', x₁ o₁' = x₂ o₂' ∧ f o₁' = f o₁ ∧ g o₂' = g o₂

/-- The same, and the shared middle has the SAME key. -/
def KMixClosed (k : X → K) (x₁ : O₁ → X) (x₂ : O₂ → X) (f : O₁ → P) (g : O₂ → Q) : Prop :=
  ∀ o₁ o₂, k (x₁ o₁) = k (x₂ o₂) →
    ∃ o₁' o₂', x₁ o₁' = x₂ o₂' ∧ k (x₁ o₁') = k (x₁ o₁) ∧ f o₁' = f o₁ ∧ g o₂' = g o₂

variable {k : X → K} {x₁ : O₁ → X} {x₂ : O₂ → X} {f : O₁ → P} {g : O₂ → Q}

/-- A shared middle is in particular a same-key pair of middles.  No premise. -/
theorem joint_le_rejoin {p : P} {q : Q} (h : Joint x₁ x₂ f g p q) : Rejoin k x₁ x₂ f g p q := by
  obtain ⟨o₁, o₂, e, hp, hq⟩ := h
  exact ⟨o₁, o₂, congrArg k e, hp, hq⟩

theorem kjoint_le_krejoin {c : K} {p : P} {q : Q} (h : KJoint k x₁ x₂ f g c p q) :
    KRejoin k x₁ x₂ f g c p q := by
  obtain ⟨o₁, o₂, e, hc, hp, hq⟩ := h
  exact ⟨o₁, o₂, hc, by rw [← e]; exact hc, hp, hq⟩

/-- **Unkeyed criterion.**  The rejoin adds no pair exactly under `MixClosed`. -/
theorem rejoin_le_joint_iff :
    (∀ p q, Rejoin k x₁ x₂ f g p q → Joint x₁ x₂ f g p q) ↔ MixClosed k x₁ x₂ f g := by
  constructor
  · intro h o₁ o₂ e
    obtain ⟨o₁', o₂', e', hp, hq⟩ := h (f o₁) (g o₂) ⟨o₁, o₂, e, rfl, rfl⟩
    exact ⟨o₁', o₂', e', hp, hq⟩
  · rintro h p q ⟨o₁, o₂, e, rfl, rfl⟩
    obtain ⟨o₁', o₂', e', hp, hq⟩ := h o₁ o₂ e
    exact ⟨o₁', o₂', e', hp, hq⟩

/-- **Keyed criterion.**  The keyed rejoin adds no triple exactly under `KMixClosed`. -/
theorem krejoin_le_kjoint_iff :
    (∀ c p q, KRejoin k x₁ x₂ f g c p q → KJoint k x₁ x₂ f g c p q) ↔ KMixClosed k x₁ x₂ f g := by
  constructor
  · intro h o₁ o₂ e
    obtain ⟨o₁', o₂', e', hc, hp, hq⟩ := h (k (x₁ o₁)) (f o₁) (g o₂) ⟨o₁, o₂, rfl, e.symm, rfl, rfl⟩
    exact ⟨o₁', o₂', e', hc, hp, hq⟩
  · rintro h c p q ⟨o₁, o₂, hc, hc', rfl, rfl⟩
    obtain ⟨o₁', o₂', e', hk, hp, hq⟩ := h o₁ o₂ (hc.trans hc'.symm)
    exact ⟨o₁', o₂', e', hk.trans hc, hp, hq⟩

/-- Keyed implies unkeyed. -/
theorem mixClosed_of_kMixClosed (h : KMixClosed k x₁ x₂ f g) : MixClosed k x₁ x₂ f g := by
  intro o₁ o₂ e
  obtain ⟨o₁', o₂', e', -, hp, hq⟩ := h o₁ o₂ e
  exact ⟨o₁', o₂', e', hp, hq⟩

/-- **Right transport**: a right occurrence can be restarted at any left middle with the same key, keeping its
outer reading.  (The shape of Cascade `StepsLift` and of `ASIMath.ContSufficient`.) -/
def RightLift (k : X → K) (x₁ : O₁ → X) (x₂ : O₂ → X) (g : O₂ → Q) : Prop :=
  ∀ o₁ o₂, k (x₁ o₁) = k (x₂ o₂) → ∃ o₂', x₂ o₂' = x₁ o₁ ∧ g o₂' = g o₂

/-- Right transport gives the keyed criterion, with the ACTUAL left occurrence kept. -/
theorem kMixClosed_of_rightLift (h : RightLift k x₁ x₂ g) : KMixClosed k x₁ x₂ f g := by
  intro o₁ o₂ e
  obtain ⟨o₂', e', hq⟩ := h o₁ o₂ e
  exact ⟨o₁, o₂', e'.symm, rfl, rfl, hq⟩

/-- Right transport keeps the left occurrence itself: the joined pair uses `o₁`. -/
theorem rightLift_keeps_left (h : RightLift k x₁ x₂ g) (o₁ : O₁) (o₂ : O₂) (e : k (x₁ o₁) = k (x₂ o₂)) :
    ∃ o₂', x₁ o₁ = x₂ o₂' ∧ g o₂' = g o₂ := by
  obtain ⟨o₂', e', hq⟩ := h o₁ o₂ e
  exact ⟨o₂', e'.symm, hq⟩

/-- A key that separates the middles in use makes both criteria hold, with BOTH actual occurrences kept. -/
theorem kMixClosed_of_separating (h : ∀ o₁ o₂, k (x₁ o₁) = k (x₂ o₂) → x₁ o₁ = x₂ o₂) :
    KMixClosed k x₁ x₂ f g :=
  fun o₁ o₂ e => ⟨o₁, o₂, h o₁ o₂ e, rfl, rfl, rfl⟩

/-- Refining the key by any map through which it factors keeps the keyed criterion's CONCLUSION of the
unkeyed form: unkeyed mixing-closure passes to a finer key.  (Book I 8.5, first half, on a span.) -/
theorem mixClosed_of_finer {K' : Type x} (k' : X → K') (σ : K' → K) (hk : ∀ m, k m = σ (k' m))
    (h : MixClosed k x₁ x₂ f g) : MixClosed k' x₁ x₂ f g := by
  intro o₁ o₂ e
  exact h o₁ o₂ (by rw [hk, hk, e])

end Generic

/-! ## Use 1 — Book I 8.1–8.3: one occurrence set, identity middles -/

section BookI
variable {O : Type u} {K : Type x} {P : Type y} {Q : Type z}

/-- RESTATED from `Cascade.Reconstruction.MixingClosed` (source/Dynamics18/Cascade.lean L34699), verbatim body. -/
def MixingClosed (key : O → K) (f : O → P) (g : O → Q) : Prop :=
  ∀ o o' : O, key o = key o' → ∃ o'' : O, f o'' = f o ∧ g o'' = g o'

/-- RESTATED from `Cascade.Reconstruction.KeyedMixingClosed` (source/Dynamics18/Cascade.lean L34750), verbatim
body. -/
def KeyedMixingClosed (key : O → K) (f : O → P) (g : O → Q) : Prop :=
  ∀ o o' : O, key o = key o' → ∃ o'' : O, key o'' = key o ∧ f o'' = f o ∧ g o'' = g o'

theorem mixClosed_id_iff (key : O → K) (f : O → P) (g : O → Q) :
    MixClosed key (fun o : O => o) (fun o : O => o) f g ↔ MixingClosed key f g := by
  constructor
  · intro h o o' e
    obtain ⟨a, b, rfl, hp, hq⟩ := h o o' e
    exact ⟨a, hp, hq⟩
  · intro h o o' e
    obtain ⟨a, hp, hq⟩ := h o o' e
    exact ⟨a, a, rfl, hp, hq⟩

theorem kMixClosed_id_iff (key : O → K) (f : O → P) (g : O → Q) :
    KMixClosed key (fun o : O => o) (fun o : O => o) f g ↔ KeyedMixingClosed key f g := by
  constructor
  · intro h o o' e
    obtain ⟨a, b, rfl, hk, hp, hq⟩ := h o o' e
    exact ⟨a, hk, hp, hq⟩
  · intro h o o' e
    obtain ⟨a, hk, hp, hq⟩ := h o o' e
    exact ⟨a, a, rfl, hk, hp, hq⟩

end BookI

/-! ## Use 2 — Book II 6.4/6.10: the push-forward of a composite -/

section Push
variable {A : Type u} {Y : Type v}

/-- `Relation.Map R r r`, unfolded (Mathlib: `∃ a b, R a b ∧ r a = p ∧ r b = q`). -/
def Push (r : A → Y) (R : A → A → Prop) (p q : Y) : Prop := ∃ a b, R a b ∧ r a = p ∧ r b = q

/-- `Relation.Comp`, unfolded. -/
def Comp {B : Type u} (R S : B → B → Prop) (a c : B) : Prop := ∃ b, R a b ∧ S b c

variable (r : A → Y) (R S : A → A → Prop)

/-- The push-forward of the composite is the joint relation of the span
"an `R`-step and an `S`-step, with middle the bearer where the first ends and the second begins". -/
theorem push_comp_iff_joint (p q : Y) :
    Push r (Comp R S) p q ↔
      Joint (fun o : {e : A × A // R e.1 e.2} => o.1.2) (fun o : {e : A × A // S e.1 e.2} => o.1.1)
        (fun o => r o.1.1) (fun o => r o.1.2) p q := by
  constructor
  · rintro ⟨a, c, ⟨b, hab, hbc⟩, rfl, rfl⟩
    exact ⟨⟨(a, b), hab⟩, ⟨(b, c), hbc⟩, rfl, rfl, rfl⟩
  · rintro ⟨⟨⟨a, b⟩, hab⟩, ⟨⟨b', c⟩, hbc⟩, e, rfl, rfl⟩
    have e' : b = b' := e
    subst e'
    exact ⟨a, c, ⟨b, hab, hbc⟩, rfl, rfl⟩

/-- The composite of the push-forwards is the REJOIN of the same span at the key `r`. -/
theorem comp_push_iff_rejoin (p q : Y) :
    Comp (Push r R) (Push r S) p q ↔
      Rejoin r (fun o : {e : A × A // R e.1 e.2} => o.1.2) (fun o : {e : A × A // S e.1 e.2} => o.1.1)
        (fun o => r o.1.1) (fun o => r o.1.2) p q := by
  constructor
  · rintro ⟨m, ⟨a, b, hab, rfl, hm⟩, ⟨b', c, hbc, hm', rfl⟩⟩
    exact ⟨⟨(a, b), hab⟩, ⟨(b', c), hbc⟩, hm.trans hm'.symm, rfl, rfl⟩
  · rintro ⟨⟨⟨a, b⟩, hab⟩, ⟨⟨b', c⟩, hbc⟩, e, rfl, rfl⟩
    exact ⟨r b, ⟨a, b, hab, rfl, rfl⟩, ⟨b', c, hbc, e.symm, rfl⟩⟩

/-- Hence `r(R ; S) ⊆ r(R) ; r(S)` always, with equality exactly under `MixClosed` of the span. -/
theorem push_comp_le (p q : Y) (h : Push r (Comp R S) p q) : Comp (Push r R) (Push r S) p q :=
  (comp_push_iff_rejoin r R S p q).2 (joint_le_rejoin ((push_comp_iff_joint r R S p q).1 h))

theorem comp_push_le_iff :
    (∀ p q, Comp (Push r R) (Push r S) p q → Push r (Comp R S) p q) ↔
      MixClosed r (fun o : {e : A × A // R e.1 e.2} => o.1.2) (fun o : {e : A × A // S e.1 e.2} => o.1.1)
        (fun o => r o.1.1) (fun o => r o.1.2) := by
  rw [← rejoin_le_joint_iff]
  constructor
  · intro h p q hr
    exact (push_comp_iff_joint r R S p q).1 (h p q ((comp_push_iff_rejoin r R S p q).2 hr))
  · intro h p q hc
    exact (push_comp_iff_joint r R S p q).2 (h p q ((comp_push_iff_rejoin r R S p q).1 hc))

end Push

/-! ## Use 3 — Generalization09: a junction known by its key -/

section Junction
variable {X : Type u} {Y : Type v} {K : Type w}

/-- RESTATED from `ASI.Generalization01.CommonWitness` (source/Generalization16/ASI_Generalization01.lean L82),
with `a ∈ A` written `A a`. -/
def CommonWitness (v : X → K) (A B : X → Prop) : Prop :=
  ∀ a, A a → ∀ b, B b → v a = v b → ∃ x, A x ∧ B x ∧ v x = v a

/-- RESTATED from `ASI.Generalization09.OutWitness`
(returns/Generalization/09/candidate/ASI_Generalization09.lean L182), with `a ∈ A` written `A a`. -/
def OutWitness (k : X → K) (A : X → Prop) (R : X → Y → Prop) : Prop :=
  ∀ a, A a → ∀ b u, R b u → k a = k b → ∃ x, A x ∧ R x u

variable (k : X → K) (A : X → Prop) (R : X → Y → Prop)

/-- The junction span: left occurrences are the reached presents, right occurrences the pairs
(suffix start, supplied value); the middle of each is its present; the right reading is the supplied value. -/
abbrev jL : {a : X // A a} → X := fun o => o.1
abbrev jR : {e : X × Y // R e.1 e.2} → X := fun o => o.1.1
abbrev jf : {a : X // A a} → Unit := fun _ => ()
abbrev jg : {e : X × Y // R e.1 e.2} → Y := fun o => o.1.2

/-- **The G09 joint readout criterion is the keyed criterion of the junction span.** -/
theorem kMixClosed_junction_iff :
    KMixClosed k (jL A) (jR R) (jf A) (jg R) ↔ ∀ u, CommonWitness k A (fun x => R x u) := by
  constructor
  · intro h u a ha b hb e
    obtain ⟨⟨x, hx⟩, ⟨⟨x', u'⟩, hR⟩, e', hk, -, hu⟩ := h ⟨a, ha⟩ ⟨(b, u), hb⟩ e
    have e1 : x = x' := e'
    have e2 : u' = u := hu
    subst e1
    subst e2
    exact ⟨x, hx, hR, hk⟩
  · rintro h ⟨a, ha⟩ ⟨⟨b, u⟩, hb⟩ e
    obtain ⟨x, hxA, hxB, hk⟩ := h u a ha b hb e
    exact ⟨⟨x, hxA⟩, ⟨(x, u), hxB⟩, rfl, hk, rfl, rfl⟩

/-- **The G09 output-level test is the unkeyed criterion of the junction span.** -/
theorem mixClosed_junction_iff :
    MixClosed k (jL A) (jR R) (jf A) (jg R) ↔ OutWitness k A R := by
  constructor
  · intro h a ha b u hb e
    obtain ⟨⟨x, hx⟩, ⟨⟨x', u'⟩, hR⟩, e', -, hu⟩ := h ⟨a, ha⟩ ⟨(b, u), hb⟩ e
    have e1 : x = x' := e'
    have e2 : u' = u := hu
    subst e1
    subst e2
    exact ⟨x, hx, hR⟩
  · rintro h ⟨a, ha⟩ ⟨⟨b, u⟩, hb⟩ e
    obtain ⟨x, hxA, hxR⟩ := h a ha b u hb e
    exact ⟨⟨x, hxA⟩, ⟨(x, u), hxR⟩, rfl, rfl, rfl⟩

/-- The exact and coarse calculations of G09 are the joint and the rejoin of the junction span. -/
theorem exactJoin_iff_joint (u : Y) : (∃ x, A x ∧ R x u) ↔ Joint (jL A) (jR R) (jf A) (jg R) () u := by
  constructor
  · rintro ⟨x, hA, hR⟩
    exact ⟨⟨x, hA⟩, ⟨(x, u), hR⟩, rfl, rfl, rfl⟩
  · rintro ⟨⟨x, hx⟩, ⟨⟨x', u'⟩, hR⟩, e, -, hu⟩
    have e1 : x = x' := e
    have e2 : u' = u := hu
    subst e1
    subst e2
    exact ⟨x, hx, hR⟩

theorem coarseJoin_iff_rejoin (u : Y) :
    (∃ a, A a ∧ ∃ b, R b u ∧ k a = k b) ↔ Rejoin k (jL A) (jR R) (jf A) (jg R) () u := by
  constructor
  · rintro ⟨a, hA, b, hR, e⟩
    exact ⟨⟨a, hA⟩, ⟨(b, u), hR⟩, e, rfl, rfl⟩
  · rintro ⟨⟨a, ha⟩, ⟨⟨b, u'⟩, hR⟩, e, -, hu⟩
    have e2 : u' = u := hu
    subst e2
    exact ⟨a, ha, b, hR, e⟩

end Junction

/-! ## Use 4 — `ASIMath.Interface`: composition of boundary runs at a time -/

section Boundary
open ASIMath
variable {T : Type u} {V : Type v} {K : Type w} [LE T] [Std.IsLinearOrder T]
variable (D : Dyn T V) (b : V → K) (a t c : T)

/-- Left occurrences: runs over `[a, t]`.  Right occurrences: runs over `[t, c]`.  The middle of a left run is the
present it ends at; of a right run, the present it starts at.  Both at the SAME time `t` (the types force it). -/
abbrev RunL := {e : V × V // Run D a t e.1 e.2}
abbrev RunR := {e : V × V // Run D t c e.1 e.2}

/-- **A boundary run over `[a, c]` is a joint pair of the run span at any intermediate time** (the cut is
`Run.cut`, the composition `Run.seq`). -/
theorem bRun_iff_joint (hat : a ≤ t) (htc : t ≤ c) (k m : K) :
    BRun D b a c k m ↔
      Joint (fun o : RunL D a t => o.1.2) (fun o : RunR D t c => o.1.1) (fun o => b o.1.1) (fun o => b o.1.2)
        k m := by
  constructor
  · rintro ⟨x, z, rfl, rfl, r⟩
    obtain ⟨w, r₁, r₂⟩ := r.cut t hat htc
    exact ⟨⟨(x, w), r₁⟩, ⟨(w, z), r₂⟩, rfl, rfl, rfl⟩
  · rintro ⟨⟨⟨x, w⟩, r₁⟩, ⟨⟨w', z⟩, r₂⟩, e, rfl, rfl⟩
    have e' : w = w' := e
    subst e'
    exact ⟨x, z, rfl, rfl, Run.seq r₁ r₂⟩

/-- **Two boundary runs meeting at a boundary value are a rejoin pair of the run span.** -/
theorem bRun_comp_iff_rejoin (k m : K) :
    (∃ l, BRun D b a t k l ∧ BRun D b t c l m) ↔
      Rejoin b (fun o : RunL D a t => o.1.2) (fun o : RunR D t c => o.1.1) (fun o => b o.1.1)
        (fun o => b o.1.2) k m := by
  constructor
  · rintro ⟨l, ⟨x, w, rfl, hw, r₁⟩, ⟨w', z, hw', rfl, r₂⟩⟩
    exact ⟨⟨(x, w), r₁⟩, ⟨(w', z), r₂⟩, hw.trans hw'.symm, rfl, rfl⟩
  · rintro ⟨⟨⟨x, w⟩, r₁⟩, ⟨⟨w', z⟩, r₂⟩, e, rfl, rfl⟩
    exact ⟨b w, ⟨x, w, rfl, rfl, r₁⟩, ⟨w', z, e.symm, rfl, r₂⟩⟩

/-- **A continuation-sufficient boundary gives right transport**, hence the keyed criterion with the actual
prefix run kept.  The premise used from `Run`: the end of the prefix is formed (`Run.valid`). -/
theorem rightLift_of_contSufficient (hs : ContSufficient D b) :
    RightLift b (fun o : RunL D a t => o.1.2) (fun o : RunR D t c => o.1.1) (fun o : RunR D t c => b o.1.2) := by
  rintro ⟨⟨x, w⟩, r₁⟩ ⟨⟨w', z⟩, r₂⟩ e
  have hw : D.Φ w := r₁.valid.2
  obtain ⟨z', r₂', hz⟩ := hs t c w' w z hw e.symm r₂
  exact ⟨⟨(w, z'), r₂'⟩, rfl, hz⟩

theorem kMixClosed_of_contSufficient (hs : ContSufficient D b) :
    KMixClosed b (fun o : RunL D a t => o.1.2) (fun o : RunR D t c => o.1.1) (fun o : RunL D a t => b o.1.1)
      (fun o : RunR D t c => b o.1.2) :=
  kMixClosed_of_rightLift (rightLift_of_contSufficient D b a t c hs)

/-- The source theorem `bRun_comp_of_sufficient`, re-derived through the span (a check that the reading is
right, not a new result). -/
theorem bRun_comp_via_span (hs : ContSufficient D b) (hat : a ≤ t) (htc : t ≤ c) {k l m : K}
    (h₁ : BRun D b a t k l) (h₂ : BRun D b t c l m) : BRun D b a c k m := by
  have hr := (bRun_comp_iff_rejoin D b a t c k m).1 ⟨l, h₁, h₂⟩
  have hj := (rejoin_le_joint_iff.2 (mixClosed_of_kMixClosed (kMixClosed_of_contSufficient D b a t c hs))) k m hr
  exact (bRun_iff_joint D b a t c hat htc k m).2 hj

/-- The source counterexample `not_bRun_comp` is a failure of `MixClosed` for the run span of `hidDyn`. -/
theorem hid_not_mixClosed :
    ¬ MixClosed hidB (fun o : RunL hidDyn 0 0 => o.1.2) (fun o : RunR hidDyn 0 0 => o.1.1)
      (fun o => hidB o.1.1) (fun o => hidB o.1.2) := by
  intro h
  obtain ⟨h₁, h₂, h₃⟩ := not_bRun_comp
  have hr := (bRun_comp_iff_rejoin hidDyn hidB 0 0 0 (0 : Fin 3) 2).1 ⟨1, h₁, h₂⟩
  have hj := (rejoin_le_joint_iff.2 h) _ _ hr
  exact h₃ ((bRun_iff_joint hidDyn hidB 0 0 0 (Nat.le_refl 0) (Nat.le_refl 0) (0 : Fin 3) 2).2 hj)

end Boundary

end BookIII.Span
