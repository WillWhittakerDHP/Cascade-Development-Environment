import CascadeMemory.Organization.Rival.PossibleAnswers.AttributeSupply
import CascadeMemory.Organization.Rival.OneConnection

/-!
# Supply contracts that do not mention connections

A contract constrains the leaves, owners and attributes of an attributed completion together.  If it says nothing of
the connections, the landing is certainly in `S` over the completions it admits exactly when attribute 0 holds, in all
of them, on every leaf of `p₁`, `p₂` or the open interior to whose owner `q` may connect
(`certain_iff_licensed`).
`AttributeSupply.certain_iff_owners` is the case of owner-indexed lower bounds.  A contract that some completion meets
with no attribute anywhere never makes the landing certain (`AttributeSupply.lands_iff`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Rival.PossibleAnswers.AttributeSupply

open Cascade.Language Cascade.Language.Completions _root_.Form
open _root_.Organization.Rival Organization.Integrated Organization.Language.RivalTranslation

theorem certain_iff_licensed (T : Prem) (C : List ℕ → (ℕ → Option ℕ) → (ℕ → ℕ → Prop) → Prop) :
    (∀ G, (τ T).Completes G → ∀ α, C G.leaves G.owner α → sat (attrInterp (τ T) G α) Assign.empty landsInS) ↔
      ∀ G, (τ T).Completes G → ∀ α, C G.leaves G.owner α → ∀ n < 3, (τ T).lic (some 1) (some (refOf n)) = true →
        ∀ a ∈ G.leaves, G.owner a = some (refOf n) → α 0 a := by
  constructor
  · intro h G hG α hC n _ hl a ha ho
    obtain ⟨q, hq, oq⟩ : ∃ q ∈ G.leaves, G.owner q = some 1 := by
      obtain ⟨f1, -, -, -, hkn, -⟩ := variant_facts (T.outEv && T.persp) (T.outEv && T.interior && T.cross)
      obtain ⟨f, hf, ⟨o, ho, h1⟩, -⟩ := hG.kn _ hkn
      have hm := (hG.edges f hf).1
      obtain rfl := f1 o ((τ T).mem_refs_of_isHolder (hG.own _ hm o ho).1) h1
      exact ⟨_, hm, ho⟩
    obtain ⟨u1, u3, u4, u5⟩ := OneConnection.ups_eq T
    have hR : 2 ∈ (τ T).ups (refOf n) := by
      rcases leaf_ref n with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> simp [e, u3, u4, u5]
    have hG' : (τ T).Completes ⟨G.leaves, G.owner, [(q, a)]⟩ :=
      { edges := by simp [hq, ha]
        own := hG.own
        pres := hG.pres
        lic := by simpa [oq, ho] using hl
        kn := fun e he => by
          obtain rfl : e = (1, 2) := by simpa [τ, PBv, PB] using he
          exact ⟨_, List.mem_singleton_self _, ⟨1, oq, by simp [u1]⟩, _, ho, hR⟩ }
    obtain ⟨_, _, b, _, he, _, hb⟩ := (lands_iff _ _ _).1 (h _ hG' α hC)
    obtain rfl : b = a := congrArg Prod.snd (List.mem_singleton.1 he)
    exact hb
  · intro h G hG α hC
    exact (certain_iff_owners T fun o => ∀ a ∈ G.leaves, G.owner a = some o → α 0 a).2
      (fun n hn hl => h G hG α hC n hn hl) G hG α fun a ha o ho hk => hk a ha ho

end Cascade.Organization.Rival.PossibleAnswers.AttributeSupply
