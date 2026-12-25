import CascadeMemory.Assembly.Compatibility.KeyedImages
import Mathlib.Tactic.TFAE

/-!
# Rejoined triples with one origin

`KeyedImages.SingleOrigin key f g` says that a triple rejoined from two indices with one key, if it is the triple of an
index, comes from one index.

* At one index it holds iff `(key, f)` and `(key, g)` each separate that index from the others, and then both parts come
  from the index itself (`originAt_iff`).
* Globally it says that the rejoined triple determines the pair of indices (`singleOrigin_iff_injOn`).
* If all rejoined triples occur (`MixingClosed`), it holds iff the key is injective
  (`singleOrigin_iff_injective_of_mixingClosed`).  `Mixes` is not enough
  (`Examples.SecondBitAndParity.mixes_singleOrigin_not_injective`).
* If it is asked only for triples that belong to exactly one index, what is lost is that `(key, f, g)` is injective
  (`singleOrigin_iff_injective_and_unique`, `Examples.TwoCopies.unique_not_singleOrigin`).
* After pulling back along a surjection it holds iff it held before and the surjection is injective
  (`singleOrigin_comp_iff`), while `Mixes` and `MixingClosed` do not change (`KeyedImages.mixes_comp_iff`,
  `KeyedImages.mixingClosed_comp_iff`).
-/

set_option autoImplicit false

namespace Cascade.Assembly.Compatibility.KeyedImages

universe u v x y

variable {O : Type u} {K : Type v} {X : Type x} {Y : Type y}

theorem originAt_iff (key : O → K) (f : O → X) (g : O → Y) (i : O) :
    List.TFAE [
      ∀ o o', key o = key o' → key i = key o ∧ f i = f o ∧ g i = g o' → o = o',
      ∀ o o', key o = key o' → key i = key o ∧ f i = f o ∧ g i = g o' → o = i ∧ o' = i,
      (∀ o, key i = key o → f i = f o → o = i) ∧ ∀ o, key i = key o → g i = g o → o = i] := by
  tfae_have 1 → 3 := fun h =>
    ⟨fun o hk hf => h o i hk.symm ⟨hk, hf, rfl⟩, fun o hk hg => (h i o hk ⟨rfl, rfl, hg⟩).symm⟩
  tfae_have 3 → 2 := fun h o o' hk e => ⟨h.1 o e.1 e.2.1, h.2 o' (e.1.trans hk) e.2.2⟩
  tfae_have 2 → 1 := fun h o o' hk e => (h o o' hk e).1.trans (h o o' hk e).2.symm
  tfae_finish

theorem singleOrigin_iff_injOn (key : O → K) (f : O → X) (g : O → Y) :
    SingleOrigin key f g ↔
      Set.InjOn (fun e : O × O => (key e.1, f e.1, g e.2)) {e | key e.1 = key e.2} := by
  constructor
  · intro h
    obtain ⟨hf, hg⟩ := (singleOrigin_iff key f g).1 h
    rintro ⟨a, a'⟩ ha ⟨b, b'⟩ hb e
    simp only [Prod.mk.injEq, Set.mem_setOf_eq] at e ha hb
    exact Prod.ext (hf (Prod.ext e.1 e.2.1)) (hg (Prod.ext (ha.symm.trans (e.1.trans hb)) e.2.2))
  · rintro h o o' hk ⟨i, h1, h2, h3⟩
    have e := h (show (i, i) ∈ {e : O × O | key e.1 = key e.2} from rfl) (show (o, o') ∈ _ from hk)
      (by simp only [h1, h2, h3])
    exact (congrArg Prod.fst e).symm.trans (congrArg Prod.snd e)

theorem singleOrigin_iff_injective_of_mixingClosed {key : O → K} {f : O → X} {g : O → Y}
    (h : MixingClosed key f g) : SingleOrigin key f g ↔ Function.Injective key :=
  ⟨fun hs _ _ hk => hs _ _ hk (h _ _ hk), fun hk _ _ e _ => hk e⟩

theorem singleOrigin_iff_injective_and_unique (key : O → K) (f : O → X) (g : O → Y) :
    SingleOrigin key f g ↔ Function.Injective (fun o => (key o, f o, g o)) ∧
      ∀ o o', key o = key o' → (∃! i, key i = key o ∧ f i = f o ∧ g i = g o') → o = o' := by
  refine ⟨fun h => ⟨fun o o' e => ?_, fun o o' hk hu => h o o' hk hu.exists⟩, fun ⟨hi, h⟩ o o' hk ⟨i, e⟩ => ?_⟩
  · simp only [Prod.mk.injEq] at e
    exact h o o' e.1 ⟨o, rfl, rfl, e.2.2⟩
  · refine h o o' hk ⟨i, e, fun j e' => hi ?_⟩
    simp only [e.1, e.2.1, e.2.2, e'.1, e'.2.1, e'.2.2]

theorem singleOrigin_comp_iff {O' : Type*} {d : O' → O} (hd : Function.Surjective d) (key : O → K) (f : O → X)
    (g : O → Y) :
    SingleOrigin (key ∘ d) (f ∘ d) (g ∘ d) ↔ Function.Injective d ∧ SingleOrigin key f g := by
  constructor
  · refine fun h => ⟨fun a b e => h a b (congrArg key e) ⟨a, rfl, rfl, congrArg g e⟩, ?_⟩
    simp only [SingleOrigin, hd.forall]
    rintro a b hk ⟨i, hi⟩
    obtain ⟨i, rfl⟩ := hd i
    exact congrArg d (h a b hk ⟨i, hi⟩)
  · rintro ⟨hi, h⟩ a b hk ⟨i, e⟩
    exact hi (h _ _ hk ⟨d i, e⟩)

namespace Examples.SecondBitAndParity

theorem mixes_singleOrigin_not_injective :
    Mixes (Prod.fst : Bool × Bool → Bool) Prod.snd (fun o => xor o.1 o.2) ∧
      SingleOrigin (Prod.fst : Bool × Bool → Bool) Prod.snd (fun o => xor o.1 o.2) ∧
      ¬ Function.Injective (Prod.fst : Bool × Bool → Bool) := by
  unfold Mixes SingleOrigin Function.Injective
  decide

end Examples.SecondBitAndParity

namespace Examples.TwoCopies

theorem unique_not_singleOrigin :
    ∃ key f g : Bool → Unit,
      (∀ o o', key o = key o' → (∃! i, key i = key o ∧ f i = f o ∧ g i = g o') → o = o') ∧ ¬ SingleOrigin key f g :=
  ⟨fun _ => (), fun _ => (), fun _ => (),
    fun o o' _ ⟨_, _, h⟩ => (h o ⟨rfl, rfl, rfl⟩).trans (h o' ⟨rfl, rfl, rfl⟩).symm,
    fun h => Bool.false_ne_true (h false true rfl ⟨false, rfl, rfl, rfl⟩)⟩

end Examples.TwoCopies

end Cascade.Assembly.Compatibility.KeyedImages
