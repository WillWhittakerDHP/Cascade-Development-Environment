import Cascade.Reorganization
import Form.Identity
import Form.Ops.Decompose
import Form.Ops.Frame
import Form.Typed

/-!
# Exposing parts: old route answers and old constituency

Under the premises `ExposeOK`, exposing parts of an open referent leaves every answer field of a route question between
old referents unchanged, also when the parts are asserted to exist: the assertion removes completions and no answer
(`fieldA_expose`). In the organization that places each holder of a presentation under the referents containing it,
exposure under the same premises is a constituency correspondence on the old referents (`expose_constituency`).
Replacing a type hypothesis of an account leaves the observed containment, and so all constituency, as it was
(`replace_constituency`).
-/

set_option autoImplicit false

namespace Cascade.Form.Pres
open _root_.Form _root_.Form.Pres FinHigraph

variable {P : Pres} {w : ℕ} {parts : List ℕ} {opn present : Bool}

/-- `G` with one unconnected leaf for each part, numbered and owned by the part. -/
def addParts (parts : List ℕ) (G : Comp) : Comp :=
  ⟨G.leaves ++ parts, fun a => if a ∈ parts then some a else G.owner a, G.E⟩

theorem addParts_completes (h : ExposeOK P w parts) {G : Comp} (hG : P.Completes G)
    (hd : ∀ a ∈ G.leaves, a ∉ parts) : (P.expose w parts opn present).Completes (addParts parts G) := by
  have hQ := expose_cover (opn := opn) h hG
  have old : ∀ a ∈ G.leaves, (addParts parts G).owner a = G.owner a := fun a ha => by simp [addParts, hd a ha]
  have tree : SameTree (P.expose w parts opn false) (P.expose w parts opn present) := ⟨rfl, rfl, rfl⟩
  have den_old : ∀ x a, a ∈ G.leaves → (P.expose w parts opn false).den G x a →
      (P.expose w parts opn present).den (addParts parts G) x a := fun x a ha ⟨o, ho, hx⟩ =>
    ⟨o, (old a ha).trans ho, by rwa [tree.ups]⟩
  refine ⟨fun e he => ?_, fun a ha o ho => ?_, fun x hx hu => ?_, fun e he => ?_, fun e he => ?_⟩
  · exact (hG.edges e he).imp (List.mem_append_left _) (List.mem_append_left _)
  · rw [tree.isHolder, tree.isPoint]
    rcases List.mem_append.1 ha with ha | ha
    · exact hQ.own a ha o (old a ha ▸ ho)
    · obtain rfl : a = o := by simpa [addParts, ha] using ho
      have hm := h.ment
      simp only [mentionsOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hm
      have hc : (P.expose w parts opn false).hasChild a = false := by
        simp only [hasChild, expose_parent, List.any_append, Bool.or_eq_false_iff, List.any_eq_false, beq_iff_eq]
        refine ⟨fun q hq e => h.fresh a ha (e ▸ (hm.1.1.1.1 q hq).2), fun q hq e => ?_⟩
        obtain ⟨p, -, rfl⟩ := List.mem_map.1 hq
        exact h.fresh a ha (e ▸ h.w_ref)
      exact ⟨by simp [isHolder, hc, ha], fun _ => rfl⟩
  · by_cases hp : x ∈ parts
    · exact ⟨x, List.mem_append_right _ hp, x, by simp [addParts, hp], self_mem_ups _ _⟩
    · obtain ⟨a, ha, hx⟩ := hQ.pres x hx (by simp_all)
      exact ⟨a, List.mem_append_left _ ha, den_old x a ha hx⟩
  · rw [old _ (hG.edges e he).1, old _ (hG.edges e he).2]
    exact (lic_congr tree rfl rfl rfl _ _).trans (hQ.lic e he)
  · obtain ⟨f, hf, h1, h2⟩ := hQ.kn e he
    exact ⟨f, hf, den_old _ _ (hG.edges f hf).1 h1, den_old _ _ (hG.edges f hf).2 h2⟩

theorem fieldA_expose (h : ExposeOK P w parts) {S T : List ℕ} (hS : ∀ x ∈ S, x ∈ P.refs)
    (hT : ∀ y ∈ T, y ∈ P.refs) (ℓ : ℕ) : (P.expose w parts opn present).fieldA S T ℓ = P.fieldA S T ℓ := by
  refine (fieldA_expose_sub h hS hT ℓ).antisymm ?_
  rintro b ⟨G, hG, hb⟩
  obtain ⟨N, hN⟩ : ∃ N, ∀ a ∈ G.leaves ++ parts, a < N :=
    ⟨(G.leaves ++ parts).sum + 1, fun a ha => Nat.lt_succ_of_le (List.le_sum_of_mem ha)⟩
  simp only [List.mem_append, or_imp, forall_and] at hN
  let ρ : ℕ → ℕ := fun a => if a ∈ parts then a + N else a
  let ι : ℕ → ℕ := fun a => if N ≤ a then a - N else a
  have ok : RenameOK P G ρ ι := by
    refine ⟨fun a ha => ?_, fun a ha o ho hp => ?_⟩
    · by_cases hp : a ∈ parts
      · simp [ρ, ι, hp]
      · simp [ρ, ι, hp, (hN.1 a ha).not_ge]
    · have e := (hG.own a ha o ho).2 hp
      exact if_neg fun hp => h.fresh a hp (e ▸ mem_refs_of_isHolder _ (hG.own a ha o ho).1)
  have hR := rename_completes hG ok
  have hd : ∀ a ∈ (rename ρ ι G).leaves, a ∉ parts := by
    intro a ha hp
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 ha
    by_cases hc : c ∈ parts
    · exact absurd (hN.2 _ hp) (by simp [ρ, hc])
    · simp [ρ, hc] at hp
  refine ⟨_, addParts_completes h hR hd, .trans ?_ ((ans_rename hG ok S T ℓ).trans hb)⟩
  have den : ∀ x, ∀ a ∈ (rename ρ ι G).leaves,
      (P.expose w parts opn present).den (addParts parts (rename ρ ι G)) x a ↔ P.den (rename ρ ι G) x a := by
    intro x a ha
    simp only [Pres.den, addParts, if_neg (hd a ha)]
    exact exists_congr fun o => and_congr_right fun ho => by
      rw [ups_expose_old h (mem_refs_of_isHolder _ (hR.own a ha o ho).1)]
  exact RouteP.congr_on (L := (rename ρ ι G).leaves) hR.edges
    (fun a ha => exists_congr fun x => and_congr_right fun _ => den x a ha)
    (fun a ha => exists_congr fun x => and_congr_right fun _ => den x a ha)

/-- The organization of a presentation. Blob `i` stands for the `i`-th referent and contains, for each holder in that
referent, an atomic blob carrying the holder. Containment between referents is not drawn separately.
Connections, open interiors and closed boundaries are not recorded, so this places the holders and does not translate
the presentation into a higraph. -/
def organization (P : Pres) : Org where
  n := 2 * P.refs.length
  H :=
    { sub := fun i => (List.finRange _).filter fun j => i.1 < P.refs.length ∧ P.refs.length ≤ j.1 ∧
        P.isHolder (P.refs.getD (j.1 - P.refs.length) 0) = true ∧
        P.refs.getD i 0 ∈ P.ups (P.refs.getD (j.1 - P.refs.length) 0)
      comp := fun _ _ => 0
      edge := [] }
  μ := fun i => if i.1 < P.refs.length then [] else [P.refs.getD (i.1 - P.refs.length) 0]

theorem constituentOf_organization (X : Fin (organization P).n) (b : ℕ) :
    ConstituentOf (organization P).H (organization P).μ X b ↔
      if X.1 < P.refs.length then P.isHolder b = true ∧ P.refs.getD X 0 ∈ P.ups b
      else b = P.refs.getD (X.1 - P.refs.length) 0 := by
  have sub : ∀ Y c, c ∈ (organization P).H.sub Y ↔ Y.1 < P.refs.length ∧ P.refs.length ≤ c.1 ∧
      P.isHolder (P.refs.getD (c.1 - P.refs.length) 0) = true ∧
      P.refs.getD Y 0 ∈ P.ups (P.refs.getD (c.1 - P.refs.length) 0) := fun Y c =>
    (List.mem_filter.trans (and_iff_right (List.mem_finRange c))).trans decide_eq_true_iff
  have mu : ∀ Y, b ∈ (organization P).μ Y ↔ ¬ Y.1 < P.refs.length ∧ b = P.refs.getD (Y.1 - P.refs.length) 0 :=
    fun Y => by by_cases h : Y.1 < P.refs.length <;> simp [organization, h]
  have atom : ∀ Y : Fin (organization P).n, ¬ Y.1 < P.refs.length → (organization P).H.sub Y = [] :=
    fun Y hY => List.eq_nil_iff_forall_not_mem.2 fun c hc => hY ((sub Y c).1 hc).1
  have stay : ∀ Y : Fin (organization P).n, ¬ Y.1 < P.refs.length →
      ∀ a, (organization P).H.SubStar Y a → a = Y := fun Y hY a h => by
    rcases h.cases_head with h | ⟨c, hc, -⟩
    · exact h.symm
    · exact absurd ((sub Y c).1 hc).1 hY
  split_ifs with hX
  · constructor
    · rintro ⟨a, ha, -, hb⟩
      rcases ha.cases_head with rfl | ⟨c, hc, h⟩
      · exact absurd hX ((mu X).1 hb).1
      · obtain ⟨-, hl, hh, hu⟩ := (sub X c).1 hc
        obtain rfl := stay c hl.not_gt a h
        exact ((mu a).1 hb).2 ▸ ⟨hh, hu⟩
    · rintro ⟨hh, hu⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (P.mem_refs_of_isHolder hh)
      have hj' : P.refs.length + j < (organization P).n := by simp only [organization]; omega
      have e : P.refs.getD (P.refs.length + j - P.refs.length) 0 = P.refs[j] := by simp [hj]
      have hn : ¬ P.refs.length + j < P.refs.length := by omega
      exact ⟨⟨_, hj'⟩, .single ((sub X _).2 ⟨hX, Nat.le_add_right _ _, by rwa [e], by rwa [e]⟩), atom _ hn,
        (mu _).2 ⟨hn, e.symm⟩⟩
  · refine ⟨fun ⟨a, ha, _, hb⟩ => ?_, fun hb => ⟨X, .refl, atom X hX, (mu X).2 ⟨hX, hb⟩⟩⟩
    obtain rfl := stay X hX a ha
    exact ((mu a).1 hb).2

/-- The blobs of `P` among those of `P` with `k` more referents. -/
def oldBlob (P : Pres) (k X : ℕ) : ℕ :=
  if X < P.refs.length then X else if X < 2 * P.refs.length then X + k else X + 2 * k

theorem expose_constituency (h : ExposeOK P w parts) :
    ConstituencyCorrespondence (organization P) (organization (P.expose w parts opn present))
      (oldBlob P parts.length) (· ∈ P.refs) := by
  intro X b hb
  simp only [constituentOf_organization, exists_prop, expose_refs, List.length_append]
  simp only [organization, expose_refs, List.length_append]
  have get : ∀ i < P.refs.length, (P.refs ++ parts).getD i 0 = P.refs.getD i 0 := fun i hi => by
    simp [List.getElem?_append_left hi]
  by_cases h1 : X < P.refs.length
  · simp only [oldBlob, if_pos h1, isHolder_expose_old h hb, ups_expose_old h hb, get X h1,
      if_pos (Nat.lt_add_right parts.length h1)]
    exact and_congr_left fun _ => by omega
  by_cases h2 : X < 2 * P.refs.length
  · have e : X + parts.length - (P.refs.length + parts.length) = X - P.refs.length := by omega
    simp only [oldBlob, if_neg h1, if_pos h2, e, get (X - P.refs.length) (by omega),
      if_neg (show ¬ X + parts.length < P.refs.length + parts.length by omega)]
    exact and_congr_left fun _ => by omega
  · simp only [oldBlob, if_neg h1, if_neg h2]
    exact ⟨fun h => by omega, fun h => by omega⟩

theorem replace_constituency {A A' : Account} {i : ℕ} {t : Hyp} (hr : A.replace i t = some A') :
    ConstituencyCorrespondence (organization A.obs) (organization A'.obs) id (fun _ => True) := by
  rw [(A.replace_obs hr).1]
  exact fun _ _ _ => Iff.rfl

end Cascade.Form.Pres
