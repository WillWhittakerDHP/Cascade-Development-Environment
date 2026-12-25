import CascadeMemory.Observation.Retention.InformationStates
import CascadeMemory.Inquiry.ChangeVersusRevision.Change

/-!
# Which questions about the past the filtered set still answers

The filtered set determines the values of `g` on the compatible initial conditions exactly when every compatible initial
condition reaches some present condition that only initial conditions with the same value of `g` reach
(`filt_determines_past_iff`).  For deterministic dynamics this says that `g` is constant on the compatible initial
conditions with the same endpoint.

After one step the filtered set and the compatible past are the present and the past of one attribution of lawful
two-time histories, with the initial family as prior (`one_step_histories`).
-/

set_option autoImplicit false

namespace Cascade.Observation.Retention

open Cascade.Family Filtering Inquiry.ChangeVersusRevision

variable {M O T : Type} (R : M → M → Prop) (Obs : M → O → Prop)

theorem mem_filt_iff (Γ : Set M) (y : ℕ → O) (k : ℕ) (x : M) :
    x ∈ filt R Obs Γ y k ↔ ∃ m ∈ Γ, x ∈ filt R Obs {m} y k := by
  simp only [← consistent_eq_filt]
  constructor
  · rintro ⟨h, h0, h1⟩; exact ⟨h 0, h0, h, rfl, h1⟩
  · rintro ⟨m, hm, h, h0, h1⟩; exact ⟨h, Set.mem_singleton_iff.1 h0 ▸ hm, h1⟩

theorem mem_pastCompat_iff (Γ : Set M) (y : ℕ → O) (k : ℕ) (m : M) :
    m ∈ pastCompat R Obs Γ y k ↔ m ∈ Γ ∧ (filt R Obs {m} y k).Nonempty := by
  simp only [← consistent_eq_filt]
  constructor
  · rintro ⟨h, rfl, h0, h1, h2⟩; exact ⟨h0, h k, h, rfl, h1, h2, rfl⟩
  · rintro ⟨hm, x, h, h0, h1, h2, -⟩
    obtain rfl := Set.mem_singleton_iff.1 h0
    exact ⟨h, rfl, hm, h1, h2⟩

theorem filt_determines_past_iff (y : ℕ → O) (k : ℕ) (g : M → T) :
    (∀ Γ Γ', filt R Obs Γ y k = filt R Obs Γ' y k →
        g '' pastCompat R Obs Γ y k = g '' pastCompat R Obs Γ' y k) ↔
      ∀ m, (filt R Obs {m} y k).Nonempty →
        ∃ x ∈ filt R Obs {m} y k, ∀ n, x ∈ filt R Obs {n} y k → g n = g m := by
  constructor
  · intro h m hm
    by_contra! hn
    have e := h (insert m {n | g n ≠ g m}) {n | g n ≠ g m} (Set.ext fun x => by
      rw [mem_filt_iff, mem_filt_iff R Obs {n | g n ≠ g m}]
      refine ⟨?_, fun ⟨n, hn, hx⟩ => ⟨n, .inr hn, hx⟩⟩
      rintro ⟨n, rfl | hn', hx⟩
      exacts [(hn x hx).imp fun _ => And.symm, ⟨n, hn', hx⟩])
    obtain ⟨n, hn', e⟩ := e.subset ⟨m, (mem_pastCompat_iff ..).2 ⟨.inl rfl, hm⟩, rfl⟩
    exact ((mem_pastCompat_iff ..).1 hn').1 e
  · intro h
    have key {Γ Γ' : Set M} (e : filt R Obs Γ y k = filt R Obs Γ' y k) :
        g '' pastCompat R Obs Γ y k ⊆ g '' pastCompat R Obs Γ' y k := by
      rintro _ ⟨m, hm, rfl⟩
      obtain ⟨hm, hne⟩ := (mem_pastCompat_iff ..).1 hm
      obtain ⟨x, hx, hg⟩ := h m hne
      obtain ⟨n, hn, hxn⟩ := (mem_filt_iff ..).1 (e.subset ((mem_filt_iff ..).2 ⟨m, hm, hx⟩))
      exact ⟨n, (mem_pastCompat_iff ..).2 ⟨hn, x, hxn⟩, hg n hxn⟩
    exact fun Γ Γ' e => (key e).antisymm (key e.symm)

theorem one_step_histories (Γ : Set M) (y : ℕ → O) :
    let H := lawful R ∩ before (Γ ∩ {m | Obs m (y 0)}) ∩ after {m | Obs m (y 1)}
    filt R Obs Γ y 1 = present H ∧ pastCompat R Obs Γ y 1 = Prod.fst '' H := by
  refine ⟨update_eq_present R (Γ ∩ {m | Obs m (y 0)}) {m | Obs m (y 1)}, Set.ext fun m => ⟨?_, ?_⟩⟩
  · rintro ⟨x, rfl, h0, hR, hO⟩
    exact ⟨(x 0, x 1), ⟨⟨hR 0 one_pos, h0, hO 0 (by omega)⟩, hO 1 le_rfl⟩, rfl⟩
  · rintro ⟨⟨a, b⟩, ⟨⟨hR, h0, hO⟩, h1⟩, rfl⟩
    refine ⟨fun | 0 => a | _ => b, rfl, h0, fun i hi => ?_, fun i hi => ?_⟩
    · obtain rfl : i = 0 := by omega
      exact hR
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      exacts [hO, h1]

end Cascade.Observation.Retention
