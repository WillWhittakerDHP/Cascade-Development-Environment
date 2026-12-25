import CascadeMemory.Reference.Identity.SameCandidate
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Set.Finite.Lattice

/-!
# Testing the couplings of identity flags by finitely many claims

Flags `F` on handles are tested by lists of claims true at `F`: a list passes if some designation case satisfies all
of it.  Over any handles, `F` is coupled exactly when every finite list passes (`coupled_iff_finite_tests`).

* Lists of at most two claims pass exactly when identity is reflexive and symmetric (`pair_tests_iff`), so they miss
  every failure of transitivity or congruence.
* Passing every finite test does not give one case for all of `F`: with every two handles distinct there is one
  exactly when the handles are countable (`discrete_realizable_iff`), as subjects are natural numbers.
* If the couplings of `n` handles are imposed as forbidden lists of claims, there are at least `n * (n - 1).choose 2`
  of them (`le_card_forbidden`).
-/

set_option autoImplicit false

namespace Cascade.Reference.Identity

variable {H K : Type} {sub : K → Bool}

theorem coupled_iff_finite_tests (F : Flags H K) :
    Coupled sub F ↔ ∀ L : List (Claim H K), (∀ κ ∈ L, satA F κ) → ∃ c : Case H K, ∀ κ ∈ L, satD sub c κ := by
  classical
  refine ⟨fun hF L hL => ?_, fun h => ?_⟩
  · let T : Set H := {h | ∃ κ ∈ L, κ.mentions h}
    have hT : T.Finite := by
      have : T = ⋃ κ ∈ {κ | κ ∈ L}, {h | κ.mentions h} := by ext; simp [T]
      rw [this]
      refine L.finite_toSet.biUnion fun κ _ => ?_
      cases κ with
      | attr h => exact (Set.finite_singleton h).subset fun _ e => Eq.symm e
      | same h h' | apart h h' => exact (Set.toFinite {h, h'}).subset fun _ e => e.imp Eq.symm Eq.symm
    have := hT.to_subtype
    let G : Flags T K := ⟨fun x y => F.same x y, fun k x => F.val k x⟩
    have hG : Coupled sub G := ⟨fun _ => hF.refl _, fun _ _ => hF.symm _ _, fun _ _ _ => hF.trans _ _ _,
      fun k hk _ _ => hF.cong k hk _ _⟩
    obtain ⟨c, hc⟩ := (coupled_iff_view G).1 hG
    -- the case for the handles mentioned, extended arbitrarily
    have hs : ∀ x y : T, decide (c.σ x = c.σ y) = F.same x y := fun x y => congrFun₂ (congrArg Flags.same hc) x y
    have hv : ∀ k (x : T), c.«at» sub k x = F.val k x := fun k x => congrFun₂ (congrArg Flags.val hc) k x
    refine ⟨⟨fun h => if p : h ∈ T then c.σ ⟨h, p⟩ else 0, c.v, fun k h => if p : h ∈ T then c.u k ⟨h, p⟩ else false⟩,
      fun κ hκ => ?_⟩
    have ha := hL κ hκ
    have hm : ∀ h, κ.mentions h → h ∈ T := fun h p => ⟨κ, hκ, p⟩
    cases κ with
    | attr h k b =>
      have p := hm h rfl
      simpa [satD, satA, Case.at, p, ← hv k ⟨h, p⟩] using ha
    | same h h' | apart h h' =>
      have p := hm h (.inl rfl)
      have p' := hm h' (.inr rfl)
      simpa [satD, satA, p, p', ← hs ⟨h, p⟩ ⟨h', p'⟩] using ha
  · by_contra hF
    obtain ⟨L, hL, hno⟩ := uncoupled_detected F hF
    exact (h L hL).elim hno

theorem pair_tests_iff (F : Flags H K) :
    (∀ L : List (Claim H K), L.length ≤ 2 → (∀ κ ∈ L, satA F κ) → ∃ c : Case H K, ∀ κ ∈ L, satD sub c κ) ↔
      (∀ h, F.same h h = true) ∧ ∀ h h', F.same h h' = true → F.same h' h = true := by
  classical
  constructor
  · refine fun H => ⟨fun h => ?_, fun h h' e => ?_⟩ <;> by_contra hn <;> rw [Bool.not_eq_true] at hn
    · obtain ⟨c, hc⟩ := H [.apart h h] (by simp) (by simpa [satA] using hn)
      exact hc _ (List.mem_singleton_self _) rfl
    · obtain ⟨c, hc⟩ := H [.same h h', .apart h' h] (by simp) (by simp [satA, e, hn])
      exact hc (.apart h' h) (by simp) (hc (.same h h') (by simp)).symm
  · rintro ⟨hr, hs⟩
    have two : ∀ κ κ' : Claim H K, satA F κ → satA F κ' → ∃ c : Case H K, satD sub c κ ∧ satD sub c κ' := by
      have ap : ∀ x y a b, F.same x y = false → F.same a b = true →
          ∃ c : Case H K, satD sub c (.apart x y) ∧ satD sub c (.same a b) := fun x y a b h h' =>
        ⟨⟨fun z => if z = x ∨ (x = a ∨ x = b) ∧ (z = a ∨ z = b) then 0 else 1, fun _ _ => false, fun _ _ => false⟩, by
          have := hr x; have := hs a b h'; simp only [satD]; grind⟩
      have av : ∀ x y a k b, F.same x y = false →
          ∃ c : Case H K, satD sub c (.apart x y) ∧ satD sub c (.attr a k b) := fun x y a k b h =>
        ⟨⟨fun z => if z = x then 0 else 1, fun _ _ => b, fun _ _ => b⟩, by
          have := hr x; simp only [satD, Case.at]; grind⟩
      rintro (⟨a, k, b⟩ | ⟨a, b⟩ | ⟨a, b⟩) (⟨a', k', b'⟩ | ⟨a', b'⟩ | ⟨a', b'⟩) h h' <;> simp only [satA] at h h'
      · refine ⟨⟨fun z => if z = a then 0 else 1, fun k n => if n = 0 then F.val k a else F.val k a', F.val⟩, ?_⟩
        simp only [satD, Case.at]; grind
      · exact ⟨⟨fun _ => 0, fun _ _ => b, fun _ _ => b⟩, by simp [satD, Case.at]⟩
      · exact (av _ _ _ _ _ h').imp fun _ => And.symm
      · exact ⟨⟨fun _ => 0, fun _ _ => b', fun _ _ => b'⟩, by simp [satD, Case.at]⟩
      · exact ⟨⟨fun _ => 0, fun _ _ => false, fun _ _ => false⟩, rfl, rfl⟩
      · exact (ap _ _ _ _ h' h).imp fun _ => And.symm
      · exact av _ _ _ _ _ h
      · exact ap _ _ _ _ h h'
      · refine ⟨⟨fun z => if z = a then 0 else if z = b then 1 else if z = a' then 2 else 3, fun _ _ => false,
          fun _ _ => false⟩, ?_⟩
        have := hr a; have := hr a'; simp only [satD]; grind
    rintro (_ | ⟨κ, _ | ⟨κ', _ | _⟩⟩) hl hL
    · exact ⟨⟨fun _ => 0, fun _ _ => false, fun _ _ => false⟩, by simp⟩
    · simpa using two κ κ (hL κ (by simp)) (hL κ (by simp))
    · simpa using two κ κ' (hL κ (by simp)) (hL κ' (by simp))
    · simp at hl

theorem discrete_realizable_iff [DecidableEq H] (val : K → H → Bool) :
    Coupled sub ⟨fun h h' => decide (h = h'), val⟩ ∧
      ((∃ c : Case H K, view sub c = ⟨fun h h' => decide (h = h'), val⟩) ↔ Countable H) := by
  refine ⟨by constructor <;> simp +contextual, ?_, ?_⟩
  · rintro ⟨c, hc⟩
    refine Function.Injective.countable (f := c.σ) fun h h' e => ?_
    simpa [view, e] using congrFun₂ (congrArg Flags.same hc) h h'
  · intro _
    obtain ⟨f, hf⟩ := exists_injective_nat H
    refine ⟨⟨f, fun k => Function.extend f (val k) fun _ => false, val⟩, ?_⟩
    simp [view, Case.at, hf.eq_iff, hf.extend_apply]

theorem le_card_forbidden {n : ℕ} (C : Finset (List (Claim (Fin n) K)))
    (hC : ∀ F, Coupled sub F ↔ ∀ L ∈ C, ¬ ∀ κ ∈ L, satA F κ) : n * (n - 1).choose 2 ≤ C.card := by
  classical
  -- `h` identified with the members of `s`, and nothing else
  let star (h : Fin n) (s : Finset (Fin n)) : Flags (Fin n) K :=
    ⟨fun x y => decide (x = y ∨ x = h ∧ y ∈ s ∨ x ∈ s ∧ y = h), fun _ _ => false⟩
  have edge : ∀ h a b L, h ≠ a → h ≠ b → a ≠ b → (∀ κ ∈ L, satA (star h {a, b}) κ) → L ∈ C →
      .same a h ∈ L ∨ .same h a ∈ L := by
    intro h a b L ha hb hab hL hLC
    by_contra! hn
    refine (hC (star h {b})).1 ⟨?_, ?_, ?_, fun _ _ _ _ _ => rfl⟩ L hLC fun κ hκ => ?_
    · simp [star]
    · simp only [star, decide_eq_true_eq, Finset.mem_singleton]; grind
    · simp only [star, decide_eq_true_eq, Finset.mem_singleton]; grind
    · have := hL κ hκ
      cases κ <;> simp only [star, satA, decide_eq_true_eq, decide_eq_false_iff_not, Finset.mem_singleton,
        Finset.mem_insert] at this ⊢ <;> grind
  let P : Finset (Σ _ : Fin n, Finset (Fin n)) := Finset.univ.sigma fun h => (Finset.univ.erase h).powersetCard 2
  have hP : ∀ p ∈ P, ∃ a b, p.1 ≠ a ∧ p.1 ≠ b ∧ a ≠ b ∧ p.2 = {a, b} := by
    rintro ⟨h, s⟩ hp
    obtain ⟨hs, h2⟩ := Finset.mem_powersetCard.1 (Finset.mem_sigma.1 hp).2
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 h2
    exact ⟨a, b, by have := @hs a; simp at this; grind, by have := @hs b; simp at this; grind, hab, rfl⟩
  have key : ∀ p ∈ P, ∃ L ∈ C, ∀ κ ∈ L, satA (star p.1 p.2) κ := by
    intro p hp
    obtain ⟨a, b, ha, hb, hab, hs⟩ := hP p hp
    by_contra! hn
    have := ((hC (star p.1 p.2)).2 fun L hL h => (hn L hL).elim fun κ hκ => hκ.2 (h κ hκ.1)).trans a p.1 b
    simp [star, hs, ha.symm, hb.symm, hab, hb] at this
  choose! f hf hfs using key
  have hcard : P.card = n * (n - 1).choose 2 := by simp [P, Finset.card_sigma, Finset.card_powersetCard]
  rw [← hcard]
  refine Finset.card_le_card_of_injOn f hf fun p hp q hq hpq => ?_
  obtain ⟨a, b, ha, hb, hab, hs⟩ := hP p hp
  obtain ⟨a', b', ha', hb', hab', hs'⟩ := hP q hq
  have h1 := hfs p hp
  have h2 := hfs q hq
  have h3 := edge p.1 a b _ ha hb hab (hs ▸ h1) (hf p hp)
  have h4 := edge p.1 b a _ hb ha hab.symm (Finset.pair_comm a b ▸ hs ▸ h1) (hf p hp)
  rw [hpq] at h3 h4
  have e : ∀ x, .same x p.1 ∈ f q ∨ .same p.1 x ∈ f q → x = p.1 ∨ x = q.1 ∧ p.1 ∈ q.2 ∨ x ∈ q.2 ∧ p.1 = q.1 := by
    rintro x (h | h) <;> have := h2 _ h <;> simp only [star, satA, decide_eq_true_eq] at this <;> grind
  have h3 := e a h3
  have h4 := e b h4
  have : p.1 = q.1 := by grind
  refine Sigma.ext this (heq_of_eq ?_)
  rw [hs, hs'] at *
  grind

end Cascade.Reference.Identity
