import Combined.Op

/-!
# Combined.Question — `T` under reversal and under changes of the question

* **Directional duality** (`tcone_rev`): reversing every edge and exchanging sources with targets
  commutes with `T`, as lists.  This is a converse at the operation level, not an inverse:
  it relates two questions, it does not recover discarded edges.
* **Reuse after narrowing the question** (`tcone_narrow`): for `S ⊆ S'`, `T ⊆ T'`, `ℓ ≤ ℓ'`,
  `T_{S,T,ℓ} (T_{S',T',ℓ'} E) = T_{S,T,ℓ} E`.  A view computed for a broader bounded-route
  question can be reduced for a narrower one without returning to the source.  In particular
  `T_ℓ ∘ T_ℓ' = T_ℓ' ∘ T_ℓ = T_{min ℓ ℓ'}` (`tcone_bound_comm`).
* **Widening is not reusable** (`widen_not_reusable`): the view for `ℓ = 1` has lost the edges a
  bound-2 question needs; recomputation from the stored source is required.
* **Hidden route length** (`quotient_hidden_length`): merging two genuinely connected hidden
  blobs into one unit-length stand-in invents a bounded route.  This is distinct from
  `Cascade.Abstraction.zoom_spurious_path` (invented passage through a *disconnected*
  interior): here the interior is connected and only its length is lost.  A bounded-route
  summary needs its hidden lengths.
-/

namespace Combined
open Cascade Prep Reduce Ops

/-! ## Reversal -/

def _root_.Prep.GEdge.rev (e : GEdge) : GEdge := ⟨e.dst, e.src, e.gate⟩

theorem map_rev_rev (es : List GEdge) : (es.map GEdge.rev).map GEdge.rev = es := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id es]
  rfl

theorem uwalk_rev {n : Nat} {es : List GEdge} :
    ∀ {k : Nat} {a b : Fin n}, UWalk n es k a b → UWalk n (es.map GEdge.rev) k b a := by
  intro k a b h
  induction h with
  | nil a => exact UWalk.nil a
  | @cons k a m z e he hs hd _ ih =>
    exact UWalk.snoc (List.mem_map.mpr ⟨e, he, rfl⟩) hs ih hd

theorem uwalk_rev_iff {n : Nat} {es : List GEdge} {k : Nat} {a b : Fin n} :
    UWalk n (es.map GEdge.rev) k b a ↔ UWalk n es k a b := by
  constructor
  · intro h; have := uwalk_rev h; rwa [map_rev_rev] at this
  · exact uwalk_rev

theorem supported_rev_iff {n : Nat} (es : List GEdge) (S T : List (Fin n)) (ℓ : Nat) (e : GEdge) :
    Supported n (es.map GEdge.rev) T S ℓ e.rev ↔ Supported n es S T ℓ e := by
  constructor
  · rintro ⟨u, v, hu, hv, i, j, hij, ⟨z, hz, hp⟩, ⟨s, hs, hq⟩⟩
    exact ⟨v, u, hv, hu, j, i, by omega, ⟨s, hs, uwalk_rev_iff.mp hq⟩, ⟨z, hz, uwalk_rev_iff.mp hp⟩⟩
  · rintro ⟨u, v, hu, hv, i, j, hij, ⟨s, hs, hp⟩, ⟨z, hz, hq⟩⟩
    exact ⟨v, u, hv, hu, j, i, by omega, ⟨z, hz, uwalk_rev_iff.mpr hq⟩, ⟨s, hs, uwalk_rev_iff.mpr hp⟩⟩

/-- **Directional duality of `T`**, as lists. -/
theorem tcone_rev {n : Nat} (es : List GEdge) (S T : List (Fin n)) (ℓ : Nat) :
    (tcone n es S T ℓ).map GEdge.rev = tcone n (es.map GEdge.rev) T S ℓ := by
  unfold tcone
  rw [List.filter_map]
  congr 1
  apply List.filter_congr
  intro e _
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp, tPred_iff]
  exact (supported_rev_iff es S T ℓ e).symm

/-! ## Changing the question -/

theorem supported_widen {n : Nat} {es : List GEdge} {S T S' T' : List (Fin n)} {ℓ ℓ' : Nat}
    (hS : ∀ a ∈ S, a ∈ S') (hT : ∀ a ∈ T, a ∈ T') (hl : ℓ ≤ ℓ') {e : GEdge}
    (h : Supported n es S T ℓ e) : Supported n es S' T' ℓ' e := by
  obtain ⟨u, v, hu, hv, i, j, hij, ⟨s, hs, hp⟩, ⟨z, hz, hq⟩⟩ := h
  exact ⟨u, v, hu, hv, i, j, by omega, ⟨s, hS s hs, hp⟩, ⟨z, hT z hz, hq⟩⟩

/-- Witnesses of a narrower question survive the broader question's reduction. -/
theorem supported_narrow_retained {n : Nat} {es : List GEdge} {S T S' T' : List (Fin n)}
    {ℓ ℓ' : Nat} (hS : ∀ a ∈ S, a ∈ S') (hT : ∀ a ∈ T, a ∈ T') (hl : ℓ ≤ ℓ') {e : GEdge}
    (he : e ∈ es) (h : Supported n es S T ℓ e) : Supported n (tcone n es S' T' ℓ') S T ℓ e := by
  obtain ⟨u, v, hu, hv, i, j, hij, ⟨s, hs, hp⟩, ⟨z, hz, hq⟩⟩ := h
  refine ⟨u, v, hu, hv, i, j, hij, ⟨s, hs, ?_⟩, ⟨z, hz, ?_⟩⟩
  · exact uwalk_retain (S := S') (T := T') hp 0 (1 + j) ⟨s, hS s hs, UWalk.nil s⟩
      ⟨z, hT z hz, by have := UWalk.cons e he hu hv hq; rwa [show j + 1 = 1 + j by omega] at this⟩
      (by omega)
  · exact uwalk_retain (S := S') (T := T') hq (i + 1) 0
      ⟨s, hS s hs, UWalk.snoc he hv hp hu⟩ ⟨z, hT z hz, UWalk.nil z⟩ (by omega)

/-- **Reuse after narrowing the question**, as lists. -/
theorem tcone_narrow {n : Nat} (es : List GEdge) {S T S' T' : List (Fin n)} {ℓ ℓ' : Nat}
    (hS : ∀ a ∈ S, a ∈ S') (hT : ∀ a ∈ T, a ∈ T') (hl : ℓ ≤ ℓ') :
    tcone n (tcone n es S' T' ℓ') S T ℓ = tcone n es S T ℓ := by
  show (es.filter (tPred n es S' T' ℓ')).filter (tPred n (tcone n es S' T' ℓ') S T ℓ) =
    es.filter (tPred n es S T ℓ)
  rw [List.filter_filter]
  apply List.filter_congr
  intro e he
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true, tPred_iff, tPred_iff, tPred_iff]
  constructor
  · rintro ⟨h, _⟩; exact supported_mono (tcone_sub S' T' ℓ' es) h
  · intro h
    exact ⟨supported_narrow_retained hS hT hl he h, supported_widen hS hT hl h⟩

theorem tcone_bound_le {n : Nat} (es : List GEdge) (S T : List (Fin n)) {ℓ ℓ' : Nat} (hl : ℓ ≤ ℓ') :
    tcone n (tcone n es S T ℓ') S T ℓ = tcone n es S T ℓ :=
  tcone_narrow es (fun _ h => h) (fun _ h => h) hl

/-- The reverse order: a narrower view is already closed for a broader bound. -/
theorem tcone_bound_ge {n : Nat} (es : List GEdge) (S T : List (Fin n)) {ℓ ℓ' : Nat} (hl : ℓ ≤ ℓ') :
    tcone n (tcone n es S T ℓ) S T ℓ' = tcone n es S T ℓ := by
  show (tcone n es S T ℓ).filter (tPred n (tcone n es S T ℓ) S T ℓ') = tcone n es S T ℓ
  rw [List.filter_eq_self]
  intro e he
  obtain ⟨he1, he2⟩ := mem_tcone.mp he
  exact (tPred_iff _ S T ℓ' e).mpr
    (supported_widen (fun _ h => h) (fun _ h => h) hl (supported_tcone he1 he2))

/-- **`T_ℓ ∘ T_ℓ' = T_ℓ' ∘ T_ℓ = T_{min ℓ ℓ'}`**, as lists. -/
theorem tcone_bound_comm {n : Nat} (es : List GEdge) (S T : List (Fin n)) (ℓ ℓ' : Nat) :
    tcone n (tcone n es S T ℓ') S T ℓ = tcone n es S T (min ℓ ℓ') ∧
      tcone n (tcone n es S T ℓ) S T ℓ' = tcone n es S T (min ℓ ℓ') := by
  rcases Nat.le_total ℓ ℓ' with h | h
  · rw [Nat.min_eq_left h]; exact ⟨tcone_bound_le es S T h, tcone_bound_ge es S T h⟩
  · rw [Nat.min_eq_right h]; exact ⟨tcone_bound_ge es S T h, tcone_bound_le es S T h⟩

/-- **Widening the question is not reusable.** -/
theorem widen_not_reusable :
    tcone 3 (tcone 3 [ge 0 1, ge 1 2] [0] [2] 1) [0] [2] 2 = [] ∧
      tcone 3 [ge 0 1, ge 1 2] [0] [2] 2 = [ge 0 1, ge 1 2] := by decide

/-! ## Hidden route length in a unit-length stand-in -/

/-- The chain `0 → 1 → 2 → 3` (`chain4` of `Combined.Op`) has no route within two steps; merging the
connected hidden pair `{1, 2}` into blob `1` (relabel `2 ↦ 1`) with unit-length edges gives a
two-step route.  Connectivity inside the stand-in is genuine; only its length is lost. -/
theorem quotient_hidden_length (I : Input) (W : World) :
    ¬ LinkQ W 4 2 [0] [3] chain4 ∧ LinkQ W 4 2 [0] [3] [ge 0 1, ge 1 3] := by
  refine ⟨chain4_no_route I W, ⟨0, by simp, 3, by simp, 2, by omega, le_refl _, ?_⟩⟩
  exact GWalk.cons (m := 1) (ge 0 1) (by simp [ge]) rfl rfl trivial
    (GWalk.cons (ge 1 3) (by simp [ge]) rfl rfl trivial (GWalk.nil _))


/-! ## Which distances survive

Global distance invariance is false (`branch_distance_disappears`).  What does hold: at the source
of every retained edge the forward distance is unchanged, and at its target the backward
distance is unchanged (the shortest witnesses are retained). -/

theorem dist_preserved_at_retained {n : Nat} {es : List GEdge} {S T : List (Fin n)} {ℓ : Nat}
    {e : GEdge} (he : e ∈ tcone n es S T ℓ) (u v : Fin n) (hu : e.src = u.val) (hv : e.dst = v.val) :
    dFwd n (tcone n es S T ℓ) S u = dFwd n es S u ∧ dBack n (tcone n es S T ℓ) T v = dBack n es T v := by
  obtain ⟨he1, he2⟩ := mem_tcone.mp he
  obtain ⟨u', v', hu', hv', i, j, hij, hi, hj⟩ := he2
  have huu : u' = u := Fin.ext (hu'.symm.trans hu)
  have hvv : v' = v := Fin.ext (hv'.symm.trans hv)
  subst huu; subst hvv
  obtain ⟨a, ha, hai⟩ := dFwd_le hi
  obtain ⟨b, hb, hbj⟩ := dBack_le hj
  obtain ⟨⟨s, hs, hpa⟩, hmina⟩ := (dFwd_eq_some_iff es S u' a).mp ha
  obtain ⟨⟨z, hz, hqb⟩, hminb⟩ := (dBack_eq_some_iff es T v' b).mp hb
  have hpa' : UWalk n (tcone n es S T ℓ) a s u' :=
    uwalk_retain hpa 0 (1 + b) ⟨s, hs, UWalk.nil s⟩
      ⟨z, hz, by have := UWalk.cons e he1 hu' hv' hqb; rwa [show b + 1 = 1 + b by omega] at this⟩
      (by omega)
  have hqb' : UWalk n (tcone n es S T ℓ) b v' z :=
    uwalk_retain hqb (a + 1) 0 ⟨s, hs, UWalk.snoc he1 hv' hpa hu'⟩ ⟨z, hz, UWalk.nil z⟩ (by omega)
  constructor
  · rw [ha]
    apply (dFwd_eq_some_iff _ S u' a).mpr
    refine ⟨⟨s, hs, hpa'⟩, fun k hk ⟨s', hs', hw⟩ => hmina k hk ⟨s', hs', UWalk.mono (tcone_sub S T ℓ es) hw⟩⟩
  · rw [hb]
    apply (dBack_eq_some_iff _ T v' b).mpr
    refine ⟨⟨z, hz, hqb'⟩, fun k hk ⟨z', hz', hw⟩ => hminb k hk ⟨z', hz', UWalk.mono (tcone_sub S T ℓ es) hw⟩⟩

end Combined
