import COMMISSIONS.«B3-A10».histories.Records
import COMMISSIONS.«B3-A10».histories.Clocks
import COMMISSIONS.«B3-A10».histories.Ladder
import COMMISSIONS.«B3-A10».histories.Justification

/-! Retrospective consequences in the B3-A10 experimental vocabulary. -/

namespace CascadeResearch.A10Recovery

open Cascade.Sufficiency CascadeResearch.Clocks CascadeResearch.Records CascadeResearch.Histories

/-- Overlapping name scopes glue exactly when some two witnesses agree on the overlap. -/
theorem sat_append_iff_agree {H N O : Type} {cs ds : List (Clause H N O)}
    {U V : Set N} (hc : ∀ c ∈ cs, ReadsOnly c U) (hd : ∀ d ∈ ds, ReadsOnly d V) (h : H) :
    Sat (cs ++ ds) h ↔ ∃ u v : N → O,
      (∀ c ∈ cs, c h u) ∧ (∀ d ∈ ds, d h v) ∧ ∀ n ∈ U, n ∈ V → u n = v n := by
  classical
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w, w, fun c c_mem => hw c (List.mem_append_left _ c_mem),
      fun d d_mem => hw d (List.mem_append_right _ d_mem), fun _ _ _ => rfl⟩
  · rintro ⟨u, v, hu, hv, huv⟩
    refine ⟨fun n => if n ∈ U then u n else v n, fun c hmem => ?_⟩
    rcases List.mem_append.1 hmem with hm | hm
    · exact (hc c hm h _ _ fun n hn => by simp [hn]).2 (hu c hm)
    · apply (hd c hm h _ v ?_).2 (hv c hm)
      intro n hn
      by_cases hnU : n ∈ U
      · simpa [hnU] using huv n hnU hn
      · simp [hnU]

/-- Relative regradings characterize global decodability for an arbitrary calibration family. -/
theorem clock_decoder_iff_relative {E T A : Type} [Nonempty A] (G : Set (T ≃ T))
    (Q : (E → T) → A) :
    (∃ d : (E → T) → A, SuffOn (cases G) (fun p => Q p.1) reading d) ↔
      ∀ t : E → T, ∀ g ∈ G, ∀ k ∈ G, Q (k.symm ∘ (g ∘ t)) = Q t := by
  constructor
  · rintro ⟨d, hd⟩ t g hg k hk
    have heq : reading (k.symm ∘ (g ∘ t), k) = reading (t, g) := by
      funext e
      simp [reading, Function.comp_def]
    exact (hd (k.symm ∘ (g ∘ t), k) hk).trans ((congrArg d heq).trans (hd (t, g) hg).symm)
  · intro h
    classical
    by_cases hn : G.Nonempty
    · obtain ⟨k, hk⟩ := hn
      exact ⟨fun r => Q (k.symm ∘ r), fun p hp => (h p.1 p.2 hp k hk).symm⟩
    · exact ⟨fun _ => Classical.arbitrary A, fun p hp => False.elim (hn ⟨p.2, hp⟩)⟩

/-- The fibre at an actual clock reading can also be restricted by an independent history law. -/
theorem local_clock_answers {E T A : Type} (G : Set (T ≃ T)) (D : Set (E → T))
    (r : E → T) (Q : (E → T) → A) (a : A) :
    (∃ t ∈ D, ∃ g ∈ G, g ∘ t = r ∧ Q t = a) ↔
      ∃ g ∈ G, g.symm ∘ r ∈ D ∧ Q (g.symm ∘ r) = a := by
  constructor
  · rintro ⟨t, ht, g, hg, rfl, hq⟩
    have heq : g.symm ∘ (g ∘ t) = t := by funext e; simp [Function.comp_def]
    exact ⟨g, hg, heq.symm ▸ ht, heq.symm ▸ hq⟩
  · rintro ⟨g, hg, ht, hq⟩
    refine ⟨g.symm ∘ r, ht, g, hg, ?_, hq⟩
    funext e
    simp [Function.comp_def]

/-- Closed-scope step simulation and word/ending-key transport are equivalent. -/
theorem scoped_transport_iff {X L K : Type} (S : LTS X L) (κ : X → K) (P : Set X)
    (hc : Closed S P) :
    (∀ x ∈ P, ∀ x' ∈ P, κ x = κ x' → ∀ (w : List L) (z : X), Run S x w z →
       ∃ z', Run S x' w z' ∧ κ z = κ z') ↔ KeySimOn S κ P := by
  constructor
  · intro h x hx x' hx' hk a y hstep
    obtain ⟨z, hr, hz⟩ := h x hx x' hx' hk [a] y (Run.single hstep)
    obtain ⟨y', hfirst, hempty⟩ := Run.cons_iff.1 hr
    obtain rfl := Run.nil_iff.1 hempty
    exact ⟨y', hfirst, hz⟩
  · intro h x hx x' hx' hk w z hr
    exact transportOn_of_keySimOn S κ hc h hx hx' hk hr

open CascadeResearch.Revision.Labels

/-- Derivation leaves every asserted world family unchanged exactly for rules sound on the base. -/
theorem derivation_preserves_families_iff {M Tok : Type} (J : JInquiry M Tok) :
    (∀ E, fam J E = Cascade.Support.fam J.base J.content E) ↔
      ∀ t A, A ∈ J.just t → ∀ m ∈ J.base, (∀ s ∈ A, J.content s m) → J.content t m := by
  constructor
  · intro h t A hA m hm hante
    have hfamily : m ∈ fam J A := (h A).symm ▸ And.intro hm hante
    exact hfamily.2 t (In.derived hA (fun _ hs => In.asserted hs))
  · intro sound E
    apply Set.Subset.antisymm
    · intro m hm
      exact ⟨hm.1, fun t ht => hm.2 t (In.asserted ht)⟩
    · intro m hm
      refine ⟨hm.1, fun t ht => ?_⟩
      induction ht with
      | asserted hmem => exact hm.2 _ hmem
      | derived hA _ ih => exact sound _ _ hA m hm.1 ih

end CascadeResearch.A10Recovery
