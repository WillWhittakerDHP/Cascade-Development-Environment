import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».Cascade

/-!
# Book I · Reference and subject identity (1March04 candidate)

STATUS: 1March04 integrated Book I candidate, proposed, not seated.

## Question (I02)

When a record names a subject, what fixes which bearer the name refers to, and what further
premise is needed before a statement about the named bearer may be read as a statement about a
physical bearer?

## Account

Four things are kept apart: a *bearer* (an element of `B`), a *name or label* (an element of `N`),
a *description* (a predicate `d : B → Prop`), and a *register position* (an index `i : Fin k` of a
register `reg : Fin k → B`).

Stipulated premises (each a parameter of the model, warranted outside this module):

* **Per-account reference** `refers : σ → N → B → Prop`. Nothing is assumed about it: a name may
  refer to nothing, to several bearers, or to different bearers in different accounts.
* **Physical correspondence** `corr : B → P → Prop` from register bearers to physical bearers.
  It is an explicit premise; it is never derived from resolution.
* **Register correspondence** `e : B → B'` with `reg' = e ∘ reg` (`Corresponds`), and the
  statement-level transport `Transports P P' e`.

Derived results:

* Local resolution (`ResolvesIn`) and family resolution (`ResolvedOn`, the inherited `Entailed`)
  have at most one bearer (`resolvesIn_unique`, `resolvedOn_unique`).
* Coreference under a total naming map is the kernel `Setoid.ker ref` (`corefer_iff`); distinct
  names can corefer (`aliasing_example`).
* A label whose reference varies between accounts gives the inherited `MixedAnswers`, and then the
  label is resolved to no bearer at all (`mixed_label_unresolved`, `varying_label_unresolved`,
  `varying_label_example`), although it resolves uniquely in each account.
* A description can identify a bearer on its represented domain and fail to identify on a larger
  domain (`identifies_not_upward`); identification does pass to subdomains that keep the bearer
  (`identifiesOn_mono`).
* An unnamed bearer is resolved by no name on any family (`unnamed_not_resolved`, `unnamed_example`).
* Positional hazard: equal position-indexed content can be read against different bearers
  (`silent_substitution`), so a statement true at a position of one register fails at the same
  position of another (`transport_needs_correspondence`). With a warranted correspondence the
  statement transports (`transport_of_corresponds`).
* Proposed reference, resolved referent and warranted physical referent are distinct: a proposed
  name can be unresolved (`proposed_not_resolved`), and a resolved referent has different physical
  referents under two functional correspondences (`resolved_not_physical`), so the third notion
  needs the correspondence premise.

No axiom, sorry or placeholder is used.
-/

namespace CascadeGen9.BookI.Reference

open Cascade.QuestionStatus

universe u v w x y

/-! ## §1 Per-account reference and resolution -/

section Resolution

variable {σ : Type u} {N : Type v} {B : Type w}

/-- In account `s`, name `n` refers to `b` and to nothing else. -/
def ResolvesIn (refers : σ → N → B → Prop) (s : σ) (n : N) (b : B) : Prop :=
  refers s n b ∧ ∀ b', refers s n b' → b' = b

/-- On family `F`, name `n` is resolved to `b`: the inherited `Entailed` of local resolution. -/
def ResolvedOn (refers : σ → N → B → Prop) (F : σ → Prop) (n : N) (b : B) : Prop :=
  Entailed F (fun s => ResolvesIn refers s n b)

/-- Local resolution has at most one bearer. -/
theorem resolvesIn_unique {refers : σ → N → B → Prop} {s : σ} {n : N} {b b' : B}
    (h : ResolvesIn refers s n b) (h' : ResolvesIn refers s n b') : b = b' :=
  h'.2 b h.1

/-- **Family resolution has at most one bearer.** -/
theorem resolvedOn_unique {refers : σ → N → B → Prop} {F : σ → Prop} {n : N} {b b' : B}
    (h : ResolvedOn refers F n b) (h' : ResolvedOn refers F n b') : b = b' := by
  obtain ⟨⟨s, hs⟩, h1⟩ := h
  exact resolvesIn_unique (h1 s hs) (h'.2 s hs)

/-- **A label with varying reference is resolved to no bearer.** If the query "`n` refers to `b₀`"
has mixed answers on `F`, then `n` is resolved on `F` to no bearer whatever. -/
theorem mixed_label_unresolved {refers : σ → N → B → Prop} {F : σ → Prop} {n : N} {b₀ : B}
    (hm : MixedAnswers F (fun s => refers s n b₀)) : ∀ b, ¬ ResolvedOn refers F n b := by
  intro b hb
  obtain ⟨⟨s₁, hs₁, h₁⟩, ⟨s₂, hs₂, h₂⟩⟩ := hm
  have e : b₀ = b := (hb.2 s₁ hs₁).2 b₀ h₁
  exact h₂ (e ▸ (hb.2 s₂ hs₂).1)

/-- **Same name, different referents.** If `n` resolves to `b₁` in one account of `F` and to a
different `b₂` in another, `n` is resolved on `F` to no bearer. -/
theorem varying_label_unresolved {refers : σ → N → B → Prop} {F : σ → Prop} {n : N}
    {s₁ s₂ : σ} {b₁ b₂ : B} (hs₁ : F s₁) (hs₂ : F s₂)
    (h₁ : ResolvesIn refers s₁ n b₁) (h₂ : ResolvesIn refers s₂ n b₂) (hne : b₁ ≠ b₂) :
    ∀ b, ¬ ResolvedOn refers F n b := by
  intro b hb
  exact hne ((resolvesIn_unique h₁ (hb.2 s₁ hs₁)).trans
    (resolvesIn_unique h₂ (hb.2 s₂ hs₂)).symm)

end Resolution

/-- **Countermodel: a label whose referent varies between accounts.** Two accounts (`Bool`), one
label (`Unit`), two bearers (`Bool`); in account `s` the label refers to `s`. The label resolves
uniquely in each account, the query "it refers to `true`" has mixed answers on the two-account
family, and the label is resolved on that family to no bearer. -/
theorem varying_label_example :
    let refers : Bool → Unit → Bool → Prop := fun s _ b => b = s
    (∀ s, ResolvesIn refers s () s) ∧
      MixedAnswers (fun _ => True) (fun s => refers s () true) ∧
      ∀ b, ¬ ResolvedOn refers (fun _ => True) () b := by
  intro refers
  have hr : ∀ s, ResolvesIn refers s () s := fun _ => ⟨rfl, fun _ h => h⟩
  have hm : MixedAnswers (fun _ => True) (fun s => refers s () true) :=
    ⟨⟨true, trivial, rfl⟩, ⟨false, trivial, by simp [refers]⟩⟩
  exact ⟨hr, hm, mixed_label_unresolved hm⟩

/-! ## §2 Coreference as a kernel -/

section Kernel

variable {N : Type v} {B : Type w}

/-- **Coreference under a total naming map is the kernel of the map.** -/
theorem corefer_iff (ref : N → B) (n m : N) : (Setoid.ker ref).r n m ↔ ref n = ref m := Iff.rfl

end Kernel

/-- **Aliasing.** Two distinct names corefer. -/
theorem aliasing_example :
    let ref : Bool → Unit := fun _ => ()
    true ≠ false ∧ (Setoid.ker ref).r true false :=
  ⟨by decide, rfl⟩

/-! ## §3 Descriptions on a represented domain -/

section Description

variable {B : Type w}

/-- Description `d` identifies `b` on domain `D`: `b ∈ D` satisfies `d`, and is the only element
of `D` that does. -/
def IdentifiesOn (d : B → Prop) (D : Set B) (b : B) : Prop :=
  b ∈ D ∧ d b ∧ ∀ x ∈ D, d x → x = b

/-- Identification passes to a smaller domain that still contains the bearer. -/
theorem identifiesOn_mono {d : B → Prop} {D D' : Set B} {b : B} (h : IdentifiesOn d D b)
    (hsub : D' ⊆ D) (hb : b ∈ D') : IdentifiesOn d D' b :=
  ⟨hb, h.2.1, fun x hx => h.2.2 x (hsub hx)⟩

end Description

/-- **Countermodel: identification is not upward.** On the represented domain `{false}` the
description "any bearer" identifies `false`; on all of `Bool` it identifies no bearer, since the
unrepresented bearer `true` also satisfies it. -/
theorem identifies_not_upward :
    IdentifiesOn (fun _ : Bool => True) {false} false ∧
      ∀ b, ¬ IdentifiesOn (fun _ : Bool => True) Set.univ b := by
  refine ⟨⟨rfl, trivial, fun x hx _ => hx⟩, fun b h => ?_⟩
  have h1 := h.2.2 true trivial trivial
  have h2 := h.2.2 false trivial trivial
  exact Bool.noConfusion (h1.trans h2.symm)

/-! ## §4 Unnamed bearers -/

section Unnamed

variable {σ : Type u} {N : Type v} {B : Type w}

/-- No name refers to `b` in any account. -/
def Unnamed (refers : σ → N → B → Prop) (b : B) : Prop := ∀ s n, ¬ refers s n b

/-- An unnamed bearer is resolved by no name on any family. -/
theorem unnamed_not_resolved {refers : σ → N → B → Prop} {b : B} (h : Unnamed refers b)
    (F : σ → Prop) (n : N) : ¬ ResolvedOn refers F n b := by
  rintro ⟨⟨s, hs⟩, h1⟩
  exact h s n (h1 s hs).1

end Unnamed

/-- **Example.** One account, one name referring to `false`; the bearer `true` is unnamed. -/
theorem unnamed_example :
    Unnamed (fun (_ : Unit) (_ : Unit) (b : Bool) => b = false) true :=
  fun _ _ h => Bool.noConfusion h

/-! ## §5 Registers, positions and transport -/

section Register

variable {k : ℕ} {B : Type w} {B' : Type x}

/-- A warranted correspondence: the second register is the first read through `e`. -/
def Corresponds (e : B → B') (reg : Fin k → B) (reg' : Fin k → B') : Prop := reg' = e ∘ reg

/-- A statement `P` about first-register bearers transports along `e` to `P'`. -/
def Transports (P : B → Prop) (P' : B' → Prop) (e : B → B') : Prop := ∀ b, P b ↔ P' (e b)

/-- **Repair: transport under a warranted correspondence.** -/
theorem transport_of_corresponds {e : B → B'} {reg : Fin k → B} {reg' : Fin k → B'}
    {P : B → Prop} {P' : B' → Prop} (hc : Corresponds e reg reg') (ht : Transports P P' e)
    (i : Fin k) : P (reg i) ↔ P' (reg' i) := by
  rw [hc]; exact ht (reg i)

end Register

/-- Positional reading: the datum at position `i` attributed to the bearer read at `i`. -/
def attributeAt {k : ℕ} {B : Type w} {C : Type y} (reg : Fin k → B) (c : Fin k → C) :
    Fin k → B × C := fun i => (reg i, c i)

/-- **Countermodel: silent substitution.** Two registers of equal length carry equal
position-indexed content, yet the bearer read at position `0` differs, so the same datum is
attributed to different bearers. -/
theorem silent_substitution :
    ∃ (reg reg' : Fin 1 → Bool) (c c' : Fin 1 → Unit),
      c = c' ∧ reg 0 ≠ reg' 0 ∧ attributeAt reg c 0 ≠ attributeAt reg' c' 0 :=
  ⟨fun _ => false, fun _ => true, fun _ => (), fun _ => (), rfl, by decide, by decide⟩

/-- **Countermodel: transport needs the correspondence.** With the trivially transporting
identity statement, a property true of the bearer at position `0` of one register is false of the
bearer at position `0` of an equal-length register not related by `id`. -/
theorem transport_needs_correspondence :
    ∃ (reg reg' : Fin 1 → Bool) (P : Bool → Prop),
      Transports P P id ∧ ¬ Corresponds id reg reg' ∧ ¬ (P (reg 0) ↔ P (reg' 0)) := by
  refine ⟨fun _ => false, fun _ => true, fun b => b = false, fun _ => Iff.rfl, fun h => ?_, ?_⟩
  · exact Bool.noConfusion (congrFun h 0)
  · simp

/-! ## §6 Proposed, resolved and warranted physical referents -/

section Levels

variable {σ : Type u} {N : Type v} {B : Type w} {P : Type x}

/-- A proposed reference: the name occurs in the record. -/
def Proposed (record : Set N) (n : N) : Prop := n ∈ record

/-- A warranted physical referent: `n` is resolved on `F` to a register bearer `b`, and the explicit
correspondence premise `corr` takes `b` to exactly one physical bearer, namely `p`. -/
def WarrantedPhysical (refers : σ → N → B → Prop) (F : σ → Prop) (n : N) (corr : B → P → Prop)
    (p : P) : Prop :=
  ∃ b, ResolvedOn refers F n b ∧ corr b p ∧ ∀ p', corr b p' → p' = p

/-- Under one correspondence, the warranted physical referent is unique. -/
theorem warrantedPhysical_unique {refers : σ → N → B → Prop} {F : σ → Prop} {n : N}
    {corr : B → P → Prop} {p p' : P} (h : WarrantedPhysical refers F n corr p)
    (h' : WarrantedPhysical refers F n corr p') : p = p' := by
  obtain ⟨b, hb, hc, _⟩ := h
  obtain ⟨b', hb', _, hu'⟩ := h'
  rw [resolvedOn_unique hb hb'] at hc
  exact hu' p hc

end Levels

/-- **Proposed is not resolved.** A name in the record that refers to nothing is resolved to no
bearer. -/
theorem proposed_not_resolved :
    Proposed ({()} : Set Unit) () ∧
      ∀ b : Bool, ¬ ResolvedOn (fun (_ : Unit) (_ : Unit) (_ : Bool) => False) (fun _ => True) () b :=
  ⟨rfl, fun _ h => (h.2 () trivial).1⟩

/-- **Resolved is not physical.** The name is resolved in the register, yet two functional
correspondence premises give it different physical referents; the physical referent therefore
depends on the correspondence premise, not on resolution. -/
theorem resolved_not_physical :
    let refers : Unit → Unit → Unit → Prop := fun _ _ _ => True
    let corr₁ : Unit → Bool → Prop := fun _ p => p = false
    let corr₂ : Unit → Bool → Prop := fun _ p => p = true
    ResolvedOn refers (fun _ => True) () () ∧
      WarrantedPhysical refers (fun _ => True) () corr₁ false ∧
      WarrantedPhysical refers (fun _ => True) () corr₂ true ∧
      ¬ WarrantedPhysical refers (fun _ => True) () corr₁ true := by
  intro refers corr₁ corr₂
  have hr : ResolvedOn refers (fun _ => True) () () :=
    ⟨⟨(), trivial⟩, fun _ _ => ⟨trivial, fun _ _ => rfl⟩⟩
  refine ⟨hr, ⟨(), hr, rfl, fun _ h => h⟩, ⟨(), hr, rfl, fun _ h => h⟩, ?_⟩
  rintro ⟨_, _, hc, _⟩
  exact Bool.noConfusion hc

end CascadeGen9.BookI.Reference
