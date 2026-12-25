import CascadeMemory.Form.Graph.Certificates.ForbiddenBundles
import CascadeMemory.Form.Pres.DirectConnections

/-!
# Forbidden bundles: one deletion from each, and presentations

A monotone question about the installations avoiding several forbidden bundles is tested by deleting one optional edge
from each bundle (`exists_between_iff_deletions`). In a presentation the bundles are sets of connections between
declared referents, and leaves and ownership vary with the completion. For a presentation that has a completion, what
is possible under the bundles is decided on subsets of the top completion that realize the known connections
(`exists_avoiding_ans_iff`). When the presentation is resolved, what is necessary is decided on the bottom completion
(`forall_avoiding_ans_iff`), and some completion avoids the bundles iff the bottom one does (`exists_avoiding_iff`).
-/

set_option autoImplicit false

namespace Cascade.Form.Graph.Certificates.CutsAndBundles
open Cascade.Form.Pres (ans_one_iff)

theorem exists_between_iff_deletions {V ι : Type*} {K U : Set (V × V)} (hKU : K ⊆ U)
    {Bs : Set (Set (V × V))} {b : ι → Set (V × V)} (hb : ∀ i, b i ∈ Bs)
    (hBs : ∀ B ∈ Bs, B ⊆ U → ∃ i, b i ⊆ B) {q : Set (V × V) → Prop} (hq : Monotone q) :
    (∃ F ∈ Between K U Bs, q F) ↔ ∃ c : ι → V × V, (∀ i, c i ∈ b i \ K) ∧ q (U \ Set.range c) := by
  constructor
  · rintro ⟨F, ⟨hK, hU, hA⟩, h⟩
    choose c hc hcF using fun i => Set.not_subset.1 (hA _ (hb i))
    have hle : F ⊆ U \ Set.range c := fun e he => ⟨hU he, by rintro ⟨i, rfl⟩; exact hcF i he⟩
    exact ⟨c, fun i => ⟨hc i, fun h => hcF i (hK h)⟩, hq hle h⟩
  · rintro ⟨c, hc, h⟩
    refine ⟨U \ Set.range c, ⟨fun e he => ⟨hKU he, by rintro ⟨i, rfl⟩; exact (hc i).2 he⟩, Set.sdiff_subset,
      fun B hB hBc => ?_⟩, h⟩
    obtain ⟨i, hi⟩ := hBs B hB (hBc.trans Set.sdiff_subset)
    exact (hBc (hi (hc i).1)).2 ⟨i, rfl⟩

/-! ## Presentations -/

variable (P : Form.Pres)

/-- `G` is a completion of `P` in which no bundle of `Bs` is wholly installed. A bundle is a list of connections between
declared referents, installed when each is realized by a connection between their leaves. -/
def CompletesAvoiding (Bs : Set (List Form.Edge)) (G : Form.Comp) : Prop :=
  P.Completes G ∧ ∀ B ∈ Bs, ¬ ∀ e ∈ B, P.Ans G [e.1] [e.2] 1

theorem walk_edges {E : List Form.Edge} {k a c : ℕ} (w : Form.Walk E k a c) :
    ∃ p : List Form.Edge, p.length = k ∧ (∀ e ∈ p, e ∈ E) ∧ Form.Walk p k a c := by
  induction w with
  | nil a => exact ⟨[], rfl, by simp, .nil a⟩
  | cons e _ ih =>
    obtain ⟨p, hl, hp, w⟩ := ih
    exact ⟨_ :: p, congrArg (· + 1) hl, List.forall_mem_cons.2 ⟨e, hp⟩,
      .cons List.mem_cons_self (w.mono fun _ => List.mem_cons_of_mem _)⟩

theorem exists_avoiding_ans_iff (h1 : P.presOK = true) (h2 : P.knownOK = true) (Bs : Set (List Form.Edge))
    (S T : List ℕ) (ℓ : ℕ) :
    (∃ G, CompletesAvoiding P Bs G ∧ P.Ans G S T ℓ) ↔
      ∃ (κ : Form.Edge → Form.Edge) (p : List Form.Edge), p.length ≤ ℓ ∧ (∀ e ∈ p, e ∈ P.topE) ∧
        (∀ e ∈ P.known, κ e ∈ P.topE ∧ P.den P.top e.1 (κ e).1 ∧ P.den P.top e.2 (κ e).2) ∧
        P.Ans { P.top with E := p } S T ℓ ∧
        ∀ B ∈ Bs, ¬ ∀ e ∈ B, P.Ans { P.top with E := P.known.map κ ++ p } [e.1] [e.2] 1 := by
  constructor
  · rintro ⟨G, ⟨hG, hB⟩, a, c, k, ⟨x, hx, ha⟩, ⟨y, hy, hc⟩, hk, hkl, w⟩
    let t : Form.Edge → Form.Edge := fun f => (P.toTop G f.1, P.toTop G f.2)
    choose! κ hκ hκ1 hκ2 using hG.kn
    obtain ⟨p, hl, hp, w⟩ := walk_edges w
    have hw := w.map (E' := p.map t) (P.toTop G) fun e he => List.mem_map_of_mem he
    have ends : a ∈ G.leaves ∧ c ∈ G.leaves := by
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      exact ⟨(hG.edges _ (hp _ w.src_mem.choose_spec)).1, (hG.edges _ (hp _ w.dst_mem.choose_spec)).2⟩
    refine ⟨t ∘ κ, p.map t, by simp [hl, hkl], ?_, fun e he => ⟨P.toTop_edge hG (hκ e he),
      P.toTop_den hG (hG.edges _ (hκ e he)).1 (hκ1 e he), P.toTop_den hG (hG.edges _ (hκ e he)).2 (hκ2 e he)⟩,
      ⟨_, _, k, ⟨x, hx, P.toTop_den hG ends.1 ha⟩, ⟨y, hy, P.toTop_den hG ends.2 hc⟩, hk, hkl, hw⟩, ?_⟩
    · simp only [List.mem_map]
      rintro _ ⟨e, he, rfl⟩
      exact P.toTop_edge hG (hp e he)
    · refine fun B hBs h => hB B hBs fun e he => ?_
      obtain ⟨f, hf, d1, d2⟩ := ans_one_iff.1 (h e he)
      obtain ⟨f', hf', rfl⟩ : ∃ f' ∈ G.E, t f' = f := by
        obtain h | h := List.mem_append.1 hf <;> obtain ⟨e', he', rfl⟩ := List.mem_map.1 h
        exacts [⟨_, hκ e' he', rfl⟩, ⟨e', hp e' he', rfl⟩]
      have back : ∀ {z b}, b ∈ G.leaves → P.den P.top z (P.toTop G b) → P.den G z b :=
        fun hb ⟨o, ho, hz⟩ => ⟨o, (P.toTop_spec hG hb).2.symm.trans ho, hz⟩
      exact ans_one_iff.2 ⟨f', hf', back (hG.edges _ hf').1 d1, back (hG.edges _ hf').2 d2⟩
  · rintro ⟨κ, p, _, hp, hκ, ⟨a, c, k, ha, hc, hk, hkl, w⟩, hB⟩
    have sub : ∀ e ∈ P.known.map κ ++ p, e ∈ P.topE := fun e he => by
      obtain h | h := List.mem_append.1 he
      · obtain ⟨e', he', rfl⟩ := List.mem_map.1 h
        exact (hκ e' he').1
      · exact hp e h
    have ht := P.top_completes h1 h2
    exact ⟨{ P.top with E := P.known.map κ ++ p },
      ⟨⟨fun e he => ht.edges e (sub e he), ht.own, ht.pres, fun e he => ht.lic e (sub e he),
        fun e he => ⟨κ e, List.mem_append_left _ (List.mem_map_of_mem he), (hκ e he).2⟩⟩, hB⟩,
      a, c, k, ha, hc, hk, hkl, w.mono fun e he => List.mem_append_right _ he⟩

theorem exists_avoiding_iff (hs : P.struct = true) (hr : P.resolved = true) (Bs : Set (List Form.Edge)) :
    (∃ G, CompletesAvoiding P Bs G) ↔ CompletesAvoiding P Bs P.bot :=
  ⟨fun ⟨_, hG⟩ => ⟨P.bot_completes hr, fun B hB hb => hG.2 B hB fun e he => P.bot_ans hs hr hG.1 (hb e he)⟩,
    fun h => ⟨_, h⟩⟩

theorem forall_avoiding_ans_iff (hs : P.struct = true) (hr : P.resolved = true) (Bs : Set (List Form.Edge))
    (S T : List ℕ) (ℓ : ℕ) :
    (∀ G, CompletesAvoiding P Bs G → P.Ans G S T ℓ) ↔ (CompletesAvoiding P Bs P.bot → P.Ans P.bot S T ℓ) :=
  ⟨fun h => h P.bot, fun h G hG => P.bot_ans hs hr hG.1 (h ((exists_avoiding_iff P hs hr Bs).1 ⟨G, hG⟩))⟩

end Cascade.Form.Graph.Certificates.CutsAndBundles
