import Cascade.Language.Locality
import CascadeMemory.Language.Definability.PosExTopology
import CascadeMemory.Language.Horn.ReducedProducts

/-!
# Positive existential sentences and finite tables

Every positive existential sentence holds in exactly the interpretations on nonempty carriers into which one of finitely
many visible supported tables maps (`exists_tables_of_posEx`), so with `upset_defined` the positive existential classes
over `ℕ` are the up-sets of finite lists of such tables, and they are the compact open sets of `posExTopology`
(`isCompact_isOpen_iff`).  On any family of such tables, all of them for instance, `posExTopology` restricts to the
topology of all up-sets of `HomLE` (`isOpen_tables_iff`), whose compact open sets are the up-sets of finite lists
(`isCompact_isOpen_tables_iff`).  Finitely satisfiable sets of sentences hold in one ultraproduct
(`exists_ultraproduct_of_finite`), and a visible interpretation on `ℕ` maps, for a suitable ultrafilter on its
finite parts, into every ultraproduct of interpretations into which these parts map (`exists_finite_parts`).
-/

set_option autoImplicit false

namespace Cascade.Language.Definability

open Filter TopologicalSpace

variable {σ : Signature} {E : Type}

theorem sat_ultraproduct_iff [Nonempty E] {ι : Type} (U : Ultrafilter ι) (I : ι → Interp σ E) (φ : Formula σ) :
    sat (Interp.reducedProduct U I) Assign.empty φ ↔ ∀ᶠ i in (U : Filter ι), sat (I i) Assign.empty φ := by
  simpa using sat_reducedProduct_iff (F := (U : Filter ι)) (I := I) φ Assign.empty
    (.inr fun p => (em _).imp_right Ultrafilter.eventually_not.2)

theorem exists_ultraproduct_of_finite [Nonempty E] {κ : Type} {ψ : Formula σ} {θ : κ → Formula σ}
    (h : ∀ L : Finset κ, ∃ I : Interp σ E, sat I Assign.empty ψ ∧ ∀ k ∈ L, sat I Assign.empty (θ k)) :
    ∃ (ι : Type) (U : Ultrafilter ι) (I : ι → Interp σ E), sat (Interp.reducedProduct U I) Assign.empty ψ ∧
      ∀ k, sat (Interp.reducedProduct U I) Assign.empty (θ k) := by
  classical
  choose I hψ hθ using h
  refine ⟨Finset κ, .of atTop, I, (sat_ultraproduct_iff ..).2 (.of_forall hψ), fun k => (sat_ultraproduct_iff ..).2 ?_⟩
  exact Ultrafilter.of_le _ ((eventually_ge_atTop {k}).mono fun L hL => hθ L k (hL (Finset.mem_singleton_self k)))

/-- The part of `J` with elements and names below `n`, the sorts in `s` and the tuples in `t`. -/
noncomputable def part (J : Interp σ ℕ) (p : ℕ × Finset σ.sort × Finset (σ.rel × List ℕ)) : Table σ := by
  classical exact
    { dom := fun s => if s ∈ p.2.1 then (List.range p.1).filter (· ∈ J.dom s) else []
      const := fun c => if c < p.1 then J.const c else none
      holds := fun r => ((p.2.2.toList.filter fun q => q.1 = r).map Prod.snd).filter (J.holds r ·) }

/-- The bounds of a part give it a finite support. -/
noncomputable def partSupport (J : Interp σ ℕ) (p : ℕ × Finset σ.sort × Finset (σ.rel × List ℕ)) :
    (part J p).Support where
  sorts := p.2.1.toList
  rels := p.2.2.toList.map Prod.fst
  names := List.range p.1
  sorts_cover s e h := by by_contra hs; simp_all [part]
  rels_cover r es h := by
    simp only [part, List.mem_filter, List.mem_map] at h
    obtain ⟨⟨q, ⟨hq, hr⟩, -⟩, -⟩ := h
    exact List.mem_map.2 ⟨q, hq, by simpa using hr⟩
  names_cover c e h := by by_contra hc; simp_all [part]

theorem exists_finite_parts (J : Interp σ ℕ) (hJ : J.Visible) :
    ∃ (ι : Type) (U : Ultrafilter ι) (T : ι → Table σ),
      (∀ i, (T i).Supported ∧ (T i).toInterp.Visible ∧ HomLE (T i).toInterp J) ∧
      ∀ (E : Type) [Nonempty E] (I : ι → Interp σ E), (∀ i, Nonempty (Hom (T i).toInterp (I i))) →
        Nonempty (Hom J (Interp.reducedProduct U I)) := by
  classical
  let ι := ℕ × Finset σ.sort × Finset (σ.rel × List ℕ)
  let U : Ultrafilter ι := .of atTop
  refine ⟨ι, U, fun p => (partSupport J p).visibleTable, fun p => ⟨⟨(partSupport J p).visibleSupport⟩,
    (partSupport J p).visibleTable_visible, ?_⟩, fun E _ I hI => ?_⟩
  · rw [Table.Support.visibleTable_toInterp]
    refine ⟨⟨id, fun s e h => ?_, fun c e h => ?_, fun r es h => ?_⟩⟩
    · by_contra hn; simp_all [Interp.visiblePart, Table.toInterp, part]
    · by_contra hn; simp_all [Interp.visiblePart, Table.toInterp, part]
    · have := h.1
      simp only [Table.toInterp, part, List.mem_filter] at this
      simpa using this.2
  · have f := fun i => (hI i).some
    have hU {P : ι → Prop} (h : ∀ᶠ p in atTop, P p) : ∀ᶠ p in (U : Filter ι), P p := Ultrafilter.of_le _ h
    have hd {s e} (h : e ∈ J.dom s) : ∀ᶠ p in atTop, e ∈ (part J p).dom s :=
      (eventually_ge_atTop (e + 1, {s}, ∅)).mono fun p hp => by
        have h1 : s ∈ p.2.1 := hp.2.1 (Finset.mem_singleton_self s)
        have h2 : e < p.1 := hp.1
        simp [part, h1, h2, h]
    have hc {c e} (h : J.const c = some e) : ∀ᶠ p in atTop, (part J p).const c = some e :=
      (eventually_ge_atTop (c + 1, ∅, ∅)).mono fun p hp => by
        have h2 : c < p.1 := hp.1
        simp [part, h2, h]
    have hr {r es} (h : J.holds r es) : ∀ᶠ p in atTop, (part J p).toInterp.visiblePart.holds r es := by
      have h1 : ∀ᶠ p in atTop, ∀ e ∈ es.toFinset, (part J p).toInterp.Reachable e :=
        (eventually_all_finset _).2 fun e he => (hJ r es h e (List.mem_toFinset.1 he)).elim
          (fun ⟨s, hs⟩ => (hd hs).mono fun _ h => .inl ⟨s, h⟩) fun ⟨c, hs⟩ => (hc hs).mono fun _ h => .inr ⟨c, h⟩
      filter_upwards [h1, eventually_ge_atTop (0, ∅, {(r, es)})] with p h1 hp
      have : (r, es) ∈ p.2.2 := hp.2.2 (Finset.mem_singleton_self _)
      exact ⟨by simp [Table.toInterp, part, this, h], by simpa using h1⟩
    have ho := fun e => germ_out_ofFun (F := (U : Filter ι)) fun p => (f p).toFun e
    refine ⟨⟨fun e => Germ.ofFun fun p => (f p).toFun e, fun s e h => ?_, fun c e h => ?_, fun r es h => ?_⟩⟩
    · filter_upwards [hU (hd h), ho e] with p h h'
      rw [h']; exact (f p).dom s e h
    · refine (Term.eval_reducedProduct (ρ := Assign.empty) (t := .const c)).2 ?_
      filter_upwards [hU (hc h), ho e] with p h h'
      rw [h']; exact (f p).const c e h
    · have : ∀ᶠ p in (U : Filter ι), ∀ e ∈ es.toFinset, _ := (eventually_all_finset _).2 fun e _ => ho e
      filter_upwards [hU (hr h), this] with p h h'
      have h := (f p).holds r es (by rw [Table.Support.visibleTable_toInterp]; exact h)
      convert h using 1
      rw [List.map_map]
      exact List.map_congr_left fun e he => h' e (List.mem_toFinset.2 he)

theorem exists_table_of_sat {φ : Formula σ} (hφ : φ.PosEx) {J : Interp σ E} [Nonempty E] (h : sat J Assign.empty φ) :
    ∃ T : Table σ, T.Supported ∧ T.toInterp.Visible ∧ sat T.toInterp Assign.empty φ ∧ Nonempty (Hom T.toInterp J) := by
  obtain ⟨W, -, hW⟩ := posEx_small_model hφ h
  have hc : {e | e ∈ W ∨ ∃ c, J.const c = some e}.Countable :=
    W.finite_toSet.countable.union ((Set.countable_range J.const).preimage (Option.some_injective E))
  obtain ⟨p, hp⟩ := (hc.insert (Classical.arbitrary E)).exists_eq_range (Set.insert_nonempty ..)
  have hq {e} (he : e ∈ W ∨ ∃ c, J.const c = some e) : p (p.invFun e) = e :=
    Function.invFun_eq (show e ∈ Set.range p from hp ▸ Set.mem_insert_of_mem _ he)
  let K : Interp σ ℕ := ⟨fun s => p ⁻¹' J.dom s, fun c => (J.const c).map p.invFun, fun r es => J.holds r (es.map p)⟩
  have f : Hom K J := ⟨p, fun _ _ h => h, fun c n h => by
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [he, hq (.inr ⟨c, he⟩)], fun _ _ h => h⟩
  have g : Hom (J.restrict fun e => e ∈ W ∨ ∃ c, J.const c = some e) K :=
    ⟨p.invFun, fun s e h => by simpa [K, hq h.2] using h.1, fun c e h => congrArg (Option.map _) h, fun r es h => by
      show J.holds r _
      rw [List.map_map, List.map_congr_left (f := p ∘ p.invFun) (g := id) fun e he => hq (h.2 e he), List.map_id]
      exact h.1⟩
  obtain ⟨ι, U, T, hT, hU⟩ := exists_finite_parts K.visiblePart K.visiblePart_visible
  obtain ⟨i⟩ := hU ℕ (fun i => (T i).toInterp) fun i => ⟨Hom.id _⟩
  obtain ⟨i, hi⟩ := ((sat_ultraproduct_iff ..).1 (i.sentence_of_posEx hφ
    ((K.sentence_visiblePart_iff φ).2 (g.sentence_of_posEx hφ hW)))).exists
  exact ⟨T i, (hT i).1, (hT i).2.1, hi, ⟨f.comp (K.visiblePartHom.comp (hT i).2.2.some)⟩⟩

theorem exists_tables_of_posEx {φ : Formula σ} (hφ : φ.PosEx) :
    ∃ ts : List (Table σ), (∀ U ∈ ts, U.Supported ∧ U.toInterp.Visible) ∧
      ∀ (E : Type) [Nonempty E] (J : Interp σ E), sat J Assign.empty φ ↔ ∃ U ∈ ts, Nonempty (Hom U.toInterp J) := by
  by_contra! hn
  let κ := {T : Table σ // T.Supported ∧ T.toInterp.Visible ∧ sat T.toInterp Assign.empty φ}
  obtain ⟨ι, U, I, h1, h2⟩ := exists_ultraproduct_of_finite (E := ℕ) (ψ := φ) (θ := fun T : κ => .not T.1.canonOf)
    fun L => by
      obtain ⟨E, _, J, h⟩ := hn (L.toList.map Subtype.val)
        (by simp only [List.mem_map]; rintro _ ⟨T, -, rfl⟩; exact ⟨T.2.1, T.2.2.1⟩)
      have h : sat J Assign.empty φ ∧ ∀ T ∈ L, ¬ Nonempty (Hom T.1.toInterp J) := by
        simp only [List.mem_map, Finset.mem_toList] at h
        rcases h with ⟨hs, h⟩ | ⟨hs, _, ⟨T, -, rfl⟩, ⟨f⟩⟩
        · exact ⟨hs, fun T hT hf => (h _ ⟨T, hT, rfl⟩).false hf.some⟩
        · exact (hs (f.sentence_of_posEx hφ T.2.2.2)).elim
      obtain ⟨T, hS, hV, hs, ⟨f⟩⟩ := exists_table_of_sat hφ h.1
      exact ⟨T.toInterp, hs, fun V hV hc => h.2 V hV
        (((Table.sat_canonOf_iff V.2.1 V.2.2.1 _).1 hc).map f.comp)⟩
  obtain ⟨T, hS, hV, hs, f⟩ := exists_table_of_sat hφ h1
  exact h2 ⟨T, hS, hV, hs⟩ ((Table.sat_canonOf_iff hS hV _).2 f)

theorem isCompact_isOpen_iff {K : Set (Interp σ ℕ)} :
    IsCompact K ∧ IsOpen K ↔ ∃ φ : Formula σ, φ.PosEx ∧ K = {J | sat J Assign.empty φ} := by
  refine ⟨fun h => (exists_posEx_of_isCompact h.1 h.2).imp fun φ h => ⟨h.1, Set.ext fun J => (h.2 J).symm⟩, ?_⟩
  rintro ⟨φ, hφ, rfl⟩
  obtain ⟨ts, -, h⟩ := exists_tables_of_posEx hφ
  refine ⟨?_, isOpen_posEx hφ⟩
  have : {J : Interp σ ℕ | sat J Assign.empty φ} = ⋃ U ∈ {U | U ∈ ts}, {J | HomLE U.toInterp J} := by
    ext J; simpa [HomLE] using h ℕ J
  rw [this]
  exact ts.finite_toSet.isCompact_biUnion fun U _ => isCompact_upset _

theorem isOpen_tables_iff {Γ : Set (Interp σ ℕ)}
    (hΓ : ∀ I ∈ Γ, ∃ U : Table σ, U.Supported ∧ U.toInterp.Visible ∧ I = U.toInterp) {V : Set Γ} :
    IsOpen V ↔ ∀ I ∈ V, ∀ J : Γ, HomLE I.1 J.1 → J ∈ V := by
  constructor
  · rintro ⟨W, hW, rfl⟩ I hI J h
    exact mem_of_isOpen_of_homLE hW hI h
  · refine fun h => ⟨_, isOpen_upset (Γ := Subtype.val '' V) (by rintro _ ⟨I, -, rfl⟩; exact hΓ I.1 I.2), ?_⟩
    ext J
    constructor
    · rintro ⟨_, ⟨I, hI, rfl⟩, hIJ⟩
      exact h I hI J hIJ
    · exact fun hJ => ⟨J.1, ⟨J, hJ, rfl⟩, HomLE.refl _⟩

theorem isCompact_isOpen_tables_iff {Γ : Set (Interp σ ℕ)}
    (hΓ : ∀ I ∈ Γ, ∃ U : Table σ, U.Supported ∧ U.toInterp.Visible ∧ I = U.toInterp) {V : Set Γ} :
    IsCompact V ∧ IsOpen V ↔ ∃ t : Finset Γ, V = {J | ∃ I ∈ t, HomLE I.1 J.1} := by
  have ho (I : Γ) : IsOpen {J : Γ | HomLE I.1 J.1} := (isOpen_tables_iff hΓ).2 fun _ h _ h' => HomLE.trans h h'
  constructor
  · rintro ⟨hc, hV⟩
    obtain ⟨t, ht⟩ := hc.elim_finite_subcover (fun I : V => {J : Γ | HomLE I.1.1 J.1}) (fun I => ho I.1)
      fun J hJ => Set.mem_iUnion.2 ⟨⟨J, hJ⟩, HomLE.refl _⟩
    refine ⟨t.map (.subtype _), Set.ext fun J => ⟨fun hJ => ?_, ?_⟩⟩
    · obtain ⟨I, hI, h⟩ := Set.mem_iUnion₂.1 (ht hJ)
      exact ⟨I.1, Finset.mem_map_of_mem _ hI, h⟩
    · rintro ⟨_, hI, h⟩
      obtain ⟨I, -, rfl⟩ := Finset.mem_map.1 hI
      exact (isOpen_tables_iff hΓ).1 hV I.1 I.2 J h
  · rintro ⟨t, rfl⟩
    have : {J : Γ | ∃ I ∈ t, HomLE I.1 J.1} = ⋃ I ∈ (t : Set Γ), {J : Γ | HomLE I.1 J.1} := by ext; simp
    rw [this]
    refine ⟨t.finite_toSet.isCompact_biUnion fun I _ => isCompact_of_finite_subcover fun W hW hc => ?_,
      isOpen_biUnion fun I _ => ho I⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hc (HomLE.refl I.1))
    exact ⟨{i}, fun J hJ => by simpa using (isOpen_tables_iff hΓ).1 (hW i) I hi J hJ⟩

end Cascade.Language.Definability
