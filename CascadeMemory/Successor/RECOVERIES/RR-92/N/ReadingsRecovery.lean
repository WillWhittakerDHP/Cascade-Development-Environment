import Cascade.Answer.Readings

/-!
# RR-92 (N): new arguments about reading spaces (Cascade 1.0.1)

* N1 `uniformInvariant_fixedInvariant`: uniform invariance (any observation) implies family-fixed
  invariance (stated in Book I §8.2, not a declaration at 1.0.1).
* N2 `uniformInvariant_mono`: invariance over readings uniform through `π'` implies invariance over
  readings uniform through any coarser observation `f ∘ π'`.
* N3 `uniformInvariant_id_iff`, `uniformInvariant_const_iff`: the two ends of that order are
  completion-relative invariance (identity) and family-fixed invariance (a constant observation).
* N4 `fixedInvariant_not_uniformInvariant`: family-fixed invariance does not imply uniform invariance
  (degenerate witness: the identity observation on `exDiffer`).
* N5 `invariant_iff_multi`: completion-relative invariance is unchanged if a reading may choose a
  nonempty *set* of meanings within the contract at each member (the field pooling them).
* N6 `invariant_not_hereditary`, `invariant_not_upward`: invariance is preserved neither by
  shrinking the stratum nor by enlarging it.
* N7 `invariant_iff_fixedImage`, `forced_iff_fibre`: the reading space is a fixed-image family of
  (member, reading) pairs viewed by the first projection; invariance is uniqueness of the outcome
  union over all subfamilies with the full stratum as image (the shape of RR-06's
  `SupplyRecovery.fixed_image_exact_iff`, restated here, not imported).
* N8 `fixedInvariant_not_uniformInvariant_fst`: the same strictness through a non-injective
  observation.
* N9 `forced_not_attained`: the forced answers need not be the field of any relative reading.
-/

namespace RR92
open Cascade Cascade.Answer.Readings Cascade.Answer.Readings.Space

variable {X Sig A : Type}

/-! ## N1–N4: the hierarchy of uniform readings -/

theorem uniformInvariant_fixedInvariant {Y : Type} {S : Space X Sig A} (π : X → Y)
    (h : S.UniformInvariant π) : S.FixedInvariant :=
  fun σ σ' hσ hσ' => h _ _ (fixed_relative hσ) (fixed_relative hσ') (fixed_factors π σ)
    (fixed_factors π σ')

theorem uniformInvariant_mono {Y Y' : Type} {S : Space X Sig A} (π' : X → Y') (f : Y' → Y)
    (h : S.UniformInvariant π') : S.UniformInvariant (f ∘ π') := by
  rintro M M' hM hM' ⟨g, hg⟩ ⟨g', hg'⟩
  exact h M M' hM hM' ⟨g ∘ f, fun x => hg x⟩ ⟨g' ∘ f, fun x => hg' x⟩

theorem uniformInvariant_id_iff {S : Space X Sig A} : S.UniformInvariant id ↔ S.Invariant :=
  ⟨fun h M M' hM hM' => h M M' hM hM' ⟨M, fun _ => rfl⟩ ⟨M', fun _ => rfl⟩,
   fun h => invariant_uniformInvariant id h⟩

theorem uniformInvariant_const_iff {S : Space X Sig A} :
    S.UniformInvariant (fun _ : X => ()) ↔ S.FixedInvariant := by
  constructor
  · exact uniformInvariant_fixedInvariant _
  · rintro h M M' hM hM' ⟨g, hg⟩ ⟨g', hg'⟩
    have e1 : M = fun _ => g () := funext hg
    have e2 : M' = fun _ => g' () := funext hg'
    subst e1 e2
    exact h _ _ hM hM'

theorem fixedInvariant_not_uniformInvariant :
    ∃ π : Bool → Bool, exDiffer.FixedInvariant ∧ ¬ exDiffer.UniformInvariant π :=
  ⟨id, fixedInvariant_not_invariant.1,
   fun h => fixedInvariant_not_invariant.2 (uniformInvariant_id_iff.mp h)⟩

/-! ## N5: multi-valued readings -/

/-- A multi-reading chooses, at each stratum member, a nonempty set of meanings within the contract. -/
def MultiRelative (S : Space X Sig A) (G : X → Set Sig) : Prop :=
  ∀ x, S.base x → (G x).Nonempty ∧ ∀ σ ∈ G x, S.within x σ

/-- Its field pools every chosen meaning. -/
def multiField (S : Space X Sig A) (G : X → Set Sig) : Set A :=
  {a | ∃ x, S.base x ∧ ∃ σ ∈ G x, S.cons x σ ∧ S.ans x σ = a}

def MultiInvariant (S : Space X Sig A) : Prop :=
  ∀ G G', MultiRelative S G → MultiRelative S G' → multiField S G = multiField S G'

theorem multiField_singleton (S : Space X Sig A) (M : X → Sig) :
    multiField S (fun x => {M x}) = S.field M := by
  ext a
  rw [field_mem_iff]
  constructor
  · rintro ⟨x, hb, σ, hσ, hc, he⟩
    rw [Set.mem_singleton_iff] at hσ; subst hσ; exact ⟨x, hb, hc, he⟩
  · rintro ⟨x, hb, hc, he⟩; exact ⟨x, hb, M x, rfl, hc, he⟩

theorem multiRelative_singleton {S : Space X Sig A} {M : X → Sig} (hM : S.Relative M) :
    MultiRelative S (fun x => {M x}) :=
  fun x hb => ⟨⟨M x, rfl⟩, fun σ hσ => by rw [Set.mem_singleton_iff] at hσ; subst hσ; exact hM x hb⟩

/-- Under invariance every multi-reading has the possible answers as its field. -/
theorem multiField_eq_possible {S : Space X Sig A} (hi : S.Invariant) {G : X → Set Sig}
    (hG : MultiRelative S G) : multiField S G = {a | S.Possible a} := by
  ext a
  constructor
  · rintro ⟨x, hb, σ, hσ, hc, he⟩; exact ⟨x, hb, σ, (hG x hb).2 σ hσ, hc, he⟩
  · intro hp
    obtain ⟨x, hb, hf⟩ := invariant_iff.mp hi a hp
    obtain ⟨σ, hσ⟩ := (hG x hb).1
    obtain ⟨hc, he⟩ := hf σ ((hG x hb).2 σ hσ)
    exact ⟨x, hb, σ, hσ, hc, he⟩

theorem invariant_iff_multi {S : Space X Sig A} : S.Invariant ↔ MultiInvariant S := by
  constructor
  · intro hi G G' hG hG'
    rw [multiField_eq_possible hi hG, multiField_eq_possible hi hG']
  · intro hm M M' hM hM'
    rw [← multiField_singleton, ← multiField_singleton]
    exact hm _ _ (multiRelative_singleton hM) (multiRelative_singleton hM')

/-! ## N6: invariance and the stratum -/

/-- `exThree` with member `0` removed from the stratum. -/
def exThreeNo0 : Space (Fin 3) Bool Ans := { exThree with base := fun x => x ≠ 0 }

/-- **Shrinking the stratum can destroy invariance**: `exThree` is invariant; its restriction to
`{1, 2}` is not (`yes` is possible at `2` and forced nowhere). -/
theorem invariant_not_hereditary : exThree.Invariant ∧ ¬ exThreeNo0.Invariant := by
  refine ⟨invariant_not_pointwise.1, fun h => ?_⟩
  rw [invariant_iff] at h
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have hp : exThreeNo0.Possible .yes :=
    ⟨2, h20, true, trivial, Or.inr rfl, by simp [exThreeNo0, exThree]⟩
  obtain ⟨x, hx, hf⟩ := h .yes hp
  have h1 := hf true trivial
  have h2 := hf false trivial
  rcases x with ⟨_ | _ | _ | n, hn⟩
  · exact hx rfl
  · simp [exThreeNo0, exThree] at h1
  · simp [exThreeNo0, exThree] at h2
  · omega

/-- Two members: `0` answers `yes` under every reading; `1` is admitted only when the slot holds and
then answers `no`. -/
def exUp : Space (Fin 2) Bool Ans where
  base := fun _ => True
  within := fun _ _ => True
  cons := fun x σ => x = 0 ∨ σ = true
  ans := fun x _ => if x = 0 then .yes else .no

/-- The same space judged on the stratum `{0}` only. -/
def exUp0 : Space (Fin 2) Bool Ans := { exUp with base := fun x => x = 0 }

/-- **Enlarging the stratum can destroy invariance**: on `{0}` the space is invariant; adding the
open member `1` makes `no` possible and forced nowhere. -/
theorem invariant_not_upward : exUp0.Invariant ∧ ¬ exUp.Invariant := by
  constructor
  · rw [invariant_iff]
    rintro a ⟨x, hx, σ, -, -, he⟩
    refine ⟨0, rfl, fun σ' _ => ⟨Or.inl rfl, ?_⟩⟩
    change x = 0 at hx
    subst hx
    simpa [exUp0, exUp] using he
  · intro h
    rw [invariant_iff] at h
    have hp : exUp.Possible .no := ⟨1, trivial, true, trivial, Or.inr rfl, by simp [exUp]⟩
    obtain ⟨x, -, hf⟩ := h .no hp
    have h1 := hf true trivial
    have h2 := hf false trivial
    rcases x with ⟨_ | _ | n, hn⟩
    · simp [exUp] at h1
    · simp [exUp] at h2
    · omega

/-! ## N7: the reading space as a fixed-image family (bridge to the RR-06 shape) -/

/-- Union of set-valued outcomes over a family (the shape of RR-06's `outputs`, restated here). -/
def outputs {M : Type} (R : M → Set A) (G : Set M) : Set A := {a | ∃ m ∈ G, a ∈ R m}

/-- Pairs (member, reading) with the member on the stratum and the reading within its contract. -/
def pairs (S : Space X Sig A) : Set (X × Sig) := {p | S.base p.1 ∧ S.within p.1 p.2}

/-- The outcome of a pair: the answer, if the constraints hold. -/
def pairOut (S : Space X Sig A) (p : X × Sig) : Set A := {a | S.cons p.1 p.2 ∧ S.ans p.1 p.2 = a}

/-- **Completion-relative invariance is uniqueness of the outcome union over all subfamilies of the
pairs with the full stratum as retained image** (view = first projection). -/
theorem invariant_iff_fixedImage (S : Space X Sig A) :
    S.Invariant ↔ ∀ G ⊆ pairs S, ∀ H ⊆ pairs S,
      Prod.fst '' G = {x | S.base x} → Prod.fst '' H = {x | S.base x} →
      outputs (pairOut S) G = outputs (pairOut S) H := by
  rw [invariant_iff_multi]
  have toMulti : ∀ G ⊆ pairs S, Prod.fst '' G = {x | S.base x} →
      MultiRelative S (fun x => {σ | (x, σ) ∈ G}) ∧
        multiField S (fun x => {σ | (x, σ) ∈ G}) = outputs (pairOut S) G := by
    intro G hG him
    refine ⟨fun x hb => ?_, ?_⟩
    · have : x ∈ Prod.fst '' G := by rw [him]; exact hb
      obtain ⟨⟨y, σ⟩, hp, rfl⟩ := this
      exact ⟨⟨σ, hp⟩, fun τ hτ => (hG hτ).2⟩
    · ext a
      constructor
      · rintro ⟨x, -, σ, hσ, hc, he⟩; exact ⟨(x, σ), hσ, hc, he⟩
      · rintro ⟨⟨x, σ⟩, hp, hc, he⟩; exact ⟨x, (hG hp).1, σ, hp, hc, he⟩
  constructor
  · intro hm G hG H hH hGi hHi
    obtain ⟨g1, g2⟩ := toMulti G hG hGi
    obtain ⟨h1, h2⟩ := toMulti H hH hHi
    rw [← g2, ← h2]; exact hm _ _ g1 h1
  · intro hf Gm Hm hGm hHm
    let toSet : (X → Set Sig) → Set (X × Sig) := fun K => {p | S.base p.1 ∧ p.2 ∈ K p.1}
    have back : ∀ K, MultiRelative S K → toSet K ⊆ pairs S ∧
        Prod.fst '' toSet K = {x | S.base x} ∧ outputs (pairOut S) (toSet K) = multiField S K := by
      intro K hK
      refine ⟨fun p hp => ⟨hp.1, (hK p.1 hp.1).2 _ hp.2⟩, ?_, ?_⟩
      · ext x
        constructor
        · rintro ⟨p, hp, rfl⟩; exact hp.1
        · intro hb
          obtain ⟨σ, hσ⟩ := (hK x hb).1
          exact ⟨(x, σ), ⟨hb, hσ⟩, rfl⟩
      · ext a
        constructor
        · rintro ⟨⟨x, σ⟩, ⟨hb, hσ⟩, hc, he⟩; exact ⟨x, hb, σ, hσ, hc, he⟩
        · rintro ⟨x, hb, σ, hσ, hc, he⟩; exact ⟨(x, σ), ⟨hb, hσ⟩, hc, he⟩
    obtain ⟨a1, a2, a3⟩ := back Gm hGm
    obtain ⟨b1, b2, b3⟩ := back Hm hHm
    rw [← a3, ← b3]; exact hf _ a1 _ b1 a2 b2

/-- The forcing side of the same bridge: an answer is forced in the reading-space sense iff some
stratum member's whole fibre of pairs outputs it. -/
theorem forced_iff_fibre (S : Space X Sig A) (a : A) :
    S.Forced a ↔ ∃ x, S.base x ∧ ∀ p ∈ pairs S, p.1 = x → a ∈ pairOut S p := by
  constructor
  · rintro ⟨x, hb, hf⟩
    exact ⟨x, hb, fun p hp hx => by subst hx; exact hf p.2 hp.2⟩
  · rintro ⟨x, hb, hf⟩
    exact ⟨x, hb, fun σ hσ => hf (x, σ) ⟨hb, hσ⟩ rfl⟩

/-! ## N8: strictness of uniform ⇒ family-fixed through a non-injective observation -/

/-- Members are pairs; the slot holds exactly when the reading equals the first coordinate. -/
def exPair : Space (Bool × Bool) Bool Unit where
  base := fun _ => True
  within := fun _ _ => True
  cons := fun x σ => (σ = x.1)
  ans := fun _ _ => ()

/-- **Family-fixed invariance does not give uniform invariance through a non-injective
observation**: every family-fixed reading of `exPair` gives `{()}`, while the reading `!x.1`, uniform
through `Prod.fst`, empties the family. -/
theorem fixedInvariant_not_uniformInvariant_fst :
    ¬ Function.Injective (Prod.fst : Bool × Bool → Bool) ∧
      exPair.FixedInvariant ∧ ¬ exPair.UniformInvariant Prod.fst := by
  have hfix : ∀ τ : Bool, exPair.field (fun _ => τ) = {()} := by
    intro τ
    ext u
    rw [Set.mem_singleton_iff, field_mem_iff]
    exact ⟨fun _ => Subsingleton.elim _ _, fun _ => ⟨(τ, τ), trivial, rfl, Subsingleton.elim _ _⟩⟩
  refine ⟨fun h => ?_, fun σ σ' _ _ => by rw [hfix σ, hfix σ'], fun h => ?_⟩
  · have : ((true, false) : Bool × Bool) = (true, true) := h rfl
    cases this
  · have e := h (fun x => !x.1) (fun _ => true) (fun _ _ => trivial) (fun _ _ => trivial)
      ⟨fun b => !b, fun _ => rfl⟩ ⟨fun _ => true, fun _ => rfl⟩
    have hm : () ∈ exPair.field (fun _ => true) := by rw [hfix]; exact Set.mem_singleton _
    rw [← e, field_mem_iff] at hm
    obtain ⟨x, -, hc, -⟩ := hm
    cases h1 : x.1 <;> simp [exPair, h1] at hc

/-! ## N9: the forced answers need not be the field of any relative reading -/

/-- One member, two readings, both within the contract and both admitting; the answer is the
reading. -/
def exOne : Space Unit Bool Bool where
  base := fun _ => True
  within := fun _ _ => True
  cons := fun _ _ => True
  ans := fun _ σ => σ

/-- **No answer is forced, yet every relative reading has a nonempty field**: the set of forced
answers (the lower end of the sandwich `Forced ⊆ field M ⊆ Possible`) is not itself attained. -/
theorem forced_not_attained :
    (∀ a, ¬ exOne.Forced a) ∧ ∀ M, exOne.Relative M → (exOne.field M).Nonempty := by
  refine ⟨fun a hf => ?_, fun M _ => ⟨M (), exOne.field_mem_iff.mpr ⟨(), trivial, trivial, rfl⟩⟩⟩
  obtain ⟨x, _, hf⟩ := hf
  have h1 := (hf true trivial).2
  have h2 := (hf false trivial).2
  simp only [exOne] at h1 h2
  rw [← h1] at h2; cases h2

end RR92
