import CascadeMemory.Organization.Supplier.UnknownOrganization

/-!
# Families of organizations as finite lists of alternatives

Finitely many keys and bearers distinguish finitely many organizations.  So any family of organizations, however large,
contains a finite list with the same verdict for every input and question that read only those keys of those bearers
(`exists_alternatives`).  If the members are well formed and have at least the `N` blobs that the questions may name,
the procedure for listed alternatives, run on that one list without a state budget, returns the verdict over the
family (`exists_runF`).  Every well-formed organization with at least `N` blobs is such a family.
-/

set_option autoImplicit false

namespace Cascade.Organization.Supplier.ListedOrganizations
open Cascade Cascade.Reference Realization UnknownOrganization Alternatives

theorem exists_alternatives (F : Set Org) (keys : List Key) (bearers : List ℕ) :
    ∃ Os : List Org, (∀ O ∈ Os, O ∈ F) ∧
      ∀ (I : Input) (q : Question), relevantKeys I.toA q ⊆ keys → I.toA.candBearers ⊆ bearers →
        semanticAnswerF I Os q = semanticAnswerOver {A | ∃ O ∈ F, A = O.atoms} I.toA q := by
  classical
  let see : Org → Finset (Key × ℕ) := fun O => (keys ×ˢ bearers).toFinset.filter fun e => O.atoms.holds e.1 e.2
  obtain ⟨s, hs, hfin, he⟩ : ∃ s ⊆ F, s.Finite ∧ see '' s = see '' F := by
    have fin : (see '' F).Finite := ((keys ×ˢ bearers).toFinset.powerset.finite_toSet).subset (by
      rintro _ ⟨O, -, rfl⟩; exact Finset.mem_coe.2 (Finset.mem_powerset.2 (Finset.filter_subset _ _)))
    obtain ⟨s, hs, h⟩ := Set.exists_subset_bijOn F see
    exact ⟨s, hs, Set.Finite.of_finite_image (h.image_eq ▸ fin) h.injOn, h.image_eq⟩
  refine ⟨hfin.toFinset.toList, fun O hO => hs (by simpa using hO), fun I q hk hb => ?_⟩
  rw [_root_.Organization.Supplier.alternatives_eq_over]
  refine semanticAnswerOver_congr fun a => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨O, hO, rfl⟩, h⟩; exact ⟨_, ⟨O, hs (by simpa using hO), rfl⟩, h⟩
  · rintro ⟨_, ⟨O, hO, rfl⟩, ha⟩
    obtain ⟨O', hO', e⟩ := he.superset ⟨O, hO, rfl⟩
    refine ⟨_, ⟨O', by simpa using hO', rfl⟩, (possibleAnsA_congr (fun k hk' b hb' => ?_) a).2 ha⟩
    have := Finset.ext_iff.1 e (k, b)
    simpa [see, hk hk', hb hb'] using this

theorem fmlOK_mono {I : InputA} {w w' nL : ℕ} (hw : w ≤ w') : ∀ {dep : ℕ} {φ : Fml},
    Supplied.fmlOK I w nL dep φ = true → Supplied.fmlOK I w' nL dep φ = true := by
  intro dep φ
  induction φ generalizing dep with
  | not p ih => intro h; exact ih h
  | and p q ihp ihq | or p q ihp ihq | allQ p q ihp ihq | someQ p q ihp ihq =>
    intro h
    simp only [Supplied.fmlOK, Bool.and_eq_true] at h ⊢
    exact h.imp ihp ihq
  | constituent | member | inComponent | reaches =>
    intro h
    simp only [Supplied.fmlOK, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact h.imp_left fun h => h.trans_le hw
  | _ => exact id

theorem checks_mono {I : InputA} {w w' : ℕ} (hw : w ≤ w') {q : Question}
    (h : Supplied.checkWF I w = true ∧ Supplied.checkQ I w q = true) :
    Supplied.checkWF I w' = true ∧ Supplied.checkQ I w' q = true := by
  simp only [Supplied.checkWF, Supplied.checkQ, Bool.and_eq_true, List.all_eq_true] at h ⊢
  refine ⟨⟨⟨h.1.1.1, fun c hc => fmlOK_mono hw (h.1.1.2 c hc)⟩, fun i hi => ?_⟩,
    h.2.imp (fmlOK_mono hw) (fmlOK_mono hw)⟩
  have := h.1.2 i hi
  split at this <;> [exact fmlOK_mono hw this; rfl]

theorem mem_blobsIn {I : Input} {q : Question} {X : ℕ} :
    X ∈ blobsIn I q ↔ ∃ k ∈ relevantKeys I.toA q, k.whole = X := by
  have e (φ : Fml) : blobsOf φ = φ.keys.map Key.whole := by
    induction φ <;> simp_all [blobsOf, Fml.keys, Key.whole]
  simp only [blobsIn, relevantKeys, lawKeys, e, List.mem_append, List.mem_flatMap, List.mem_map, Input.toA]
  aesop

theorem exists_runF {F : Set Org} {N : ℕ} (hF : ∀ O ∈ F, O.wellFormed = true ∧ N ≤ O.n) (keys : List Key)
    (bearers : List ℕ) :
    ∃ Os : List Org, (∀ O ∈ Os, O ∈ F) ∧
      ∀ (I : Input) (q : Question), relevantKeys I.toA q ⊆ keys → I.toA.candBearers ⊆ bearers →
        Supplied.checkWF I.toA N = true → Supplied.checkQ I.toA N q = true →
          runF I Os N q none = .verdict (semanticAnswerOver {A | ∃ O ∈ F, A = O.atoms} I.toA q) := by
  obtain ⟨Os, hOs, h⟩ := exists_alternatives F keys bearers
  refine ⟨Os, hOs, fun I q hk hb hw hq => ?_⟩
  rw [← h I q hk hb]
  refine runF_eq I Os N q ?_ ?_ fun O hO => ?_
  · refine List.all_eq_true.2 fun X hX => decide_eq_true ?_
    obtain ⟨k, hk, rfl⟩ := mem_blobsIn.1 hX; exact whole_lt hw hq k hk
  · exact List.all_eq_true.2 fun O hO => decide_eq_true (hF O (hOs O hO)).2
  · have hc := checks_mono (hF O (hOs O hO)).2 ⟨hw, hq⟩
    refine ⟨?_, (_root_.Organization.Supplier.checkQ_eq (withOrg I O) q).trans hc.2⟩
    rw [_root_.Organization.Supplier.checkWF_eq, Bool.and_eq_true]
    exact ⟨(hF O (hOs O hO)).1, hc.1⟩

end Cascade.Organization.Supplier.ListedOrganizations
