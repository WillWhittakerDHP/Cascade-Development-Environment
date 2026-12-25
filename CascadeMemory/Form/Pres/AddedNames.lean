import Form.Ops.Decompose
import Form.Ops.Individuate
import Organization.Redescription

/-!
# Presentations that add names

`Adds Q P r` says that `Q` has the referents and claims of a presentation `P` and perhaps more names, and that a
partial map `r` sends each referent of `Q` to one of `P` with the same old referents at or above it, or to none if
there is no old one (`Adds`).  A completion of `Q` then has a reduct, with each leaf given to the image of its owner
(`reduct`).

* Licences, denotations of old referents and answers to route questions between old referents are those of the reduct
  (`Adds.lic`, `Adds.den`, `Adds.ans`).
* If owners go to owners, a point only from itself, and every referent that must be present in `P` must be in `Q`, the
  reduct of a completion of `Q` is one of `P` (`Adds.completes`).  If the owners of `P` own in `Q`, and only referents
  that must be present in `P` must be in `Q`, every completion of `P` is one of `Q` (`Adds.cover`).
* Under both conclusions the answer fields between old referents are equal (`Adds.fieldA_eq`).

Exposing parts of an open referent and introducing one new referent add names in this sense (`expose_adds`,
`introduce_adds`).  Exposure is also a coarsening onto the old presentation (`exposeCoarsening`).  Introduction is
not, since its new referent has no old one to go to (`introduce_not_coarsening`).
-/

set_option autoImplicit false

namespace Cascade.Form.Pres
open _root_.Form _root_.Form.Pres

/-- `Q` adds names to `P`: the claims are those of `P`, and `r` sends each owner of `Q` to the owner of `P` that
contains the same old referents (`none`: outside all of them). -/
structure Adds (Q P : Pres) (r : ℕ → Option ℕ) : Prop where
  ment : P.mentionsOK = true
  claims : Q.closedB = P.closedB ∧ Q.known = P.known ∧ Q.possible = P.possible ∧ Q.excluded = P.excluded
  sub : ∀ o ∈ P.refs, o ∈ Q.refs
  old : ∀ o ∈ P.refs, r o = some o
  ups : ∀ o ∈ Q.refs, ∀ x ∈ P.refs, x ∈ Q.ups o ↔ x ∈ P.upsO (r o)

section
variable {P Q : Pres} {r : ℕ → Option ℕ}

/-- The reduct of a completion. -/
def reduct (r : ℕ → Option ℕ) (G : Comp) : Comp := { G with owner := fun a => (G.owner a).bind r }

theorem Adds.upsO (h : Adds Q P r) {oa : Option ℕ} (ha : ∀ o, oa = some o → o ∈ Q.refs) {x : ℕ} (hx : x ∈ P.refs) :
    x ∈ Q.upsO oa ↔ x ∈ P.upsO (oa.bind r) := by
  cases oa with
  | none => simp [Pres.upsO]
  | some o => exact h.ups o (ha o rfl) x hx

theorem Adds.lic (h : Adds Q P r) {oa oc : Option ℕ} (ha : ∀ o, oa = some o → o ∈ Q.refs)
    (hc : ∀ o, oc = some o → o ∈ Q.refs) : Q.lic oa oc = P.lic (oa.bind r) (oc.bind r) := by
  obtain ⟨h1, -, h2, h3⟩ := h.claims
  have old {d x} (hd : d ∈ P.refs) (hx : x ∈ P.refs) : x ∈ Q.ups d ↔ x ∈ P.ups d := by
    rw [h.ups d (h.sub d hd) x hx, h.old d hd]; rfl
  rw [Bool.eq_iff_iff, lic_iff, lic_iff, h1, h2, h3]
  refine and_congr (not_congr <| exists_congr fun e => and_congr_right fun he => ?_)
    (forall₂_congr fun x hx => or_congr ?_ <| exists_congr fun d => and_congr_right fun hd => ?_)
  · have m := mentions_edge h.ment (.inr (.inr he))
    rw [h.upsO ha m.1, h.upsO hc m.2]
  · have m := mentions_closedB h.ment hx
    rw [h.upsO ha m, h.upsO hc m]
  · have m := mentions_edge h.ment (.inr (.inl hd))
    rw [h.upsO ha m.1, h.upsO hc m.2, old m.1 (mentions_closedB h.ment hx), old m.2 (mentions_closedB h.ment hx)]

theorem Adds.den (h : Adds Q P r) {G : Comp} {x a : ℕ} (ha : ∀ o, G.owner a = some o → o ∈ Q.refs) (hx : x ∈ P.refs) :
    Q.den G x a ↔ P.den (reduct r G) x a := by
  rw [den_iff_upsO, den_iff_upsO]; exact h.upsO ha hx

private theorem owner_mem {G : Comp} (hG : Q.Completes G) {a : ℕ} (ha : a ∈ G.leaves) (o : ℕ) (ho : G.owner a = some
  o) :
    o ∈ Q.refs := mem_refs_of_isHolder _ (hG.own a ha o ho).1

theorem Adds.completes (h : Adds Q P r)
    (hown : ∀ o, Q.isHolder o = true → ∀ o', r o = some o' → P.isHolder o' = true ∧
      (P.isPoint o' = true → Q.isPoint o = true ∧ o' = o))
    (hset : ∀ x ∈ P.refs, x ∉ P.unsettled → x ∉ Q.unsettled) {G : Comp} (hG : Q.Completes G) :
    P.Completes (reduct r G) where
  edges := hG.edges
  own a ha o' ho' := by
    obtain ⟨o, ho, hr⟩ := Option.bind_eq_some_iff.1 ho'
    obtain ⟨h1, h2⟩ := hG.own a ha o ho
    exact ⟨(hown o h1 o' hr).1, fun hp => by obtain ⟨hp, rfl⟩ := (hown o h1 o' hr).2 hp; exact h2 hp⟩
  pres x hx hu := by
    obtain ⟨a, ha, hd⟩ := hG.pres x (h.sub x hx) (hset x hx hu)
    exact ⟨a, ha, (h.den (owner_mem hG ha) hx).1 hd⟩
  lic e he := (h.lic (owner_mem hG (hG.edges e he).1) (owner_mem hG (hG.edges e he).2)).symm.trans (hG.lic e he)
  kn e he := by
    obtain ⟨f, hf, h1, h2⟩ := hG.kn e (h.claims.2.1 ▸ he)
    have m := mentions_edge h.ment (.inl he)
    exact ⟨f, hf, (h.den (owner_mem hG (hG.edges f hf).1) m.1).1 h1, (h.den (owner_mem hG (hG.edges f hf).2) m.2).1 h2⟩

theorem Adds.ans (h : Adds Q P r) {G : Comp} (hG : Q.Completes G) {S T : List ℕ} (hS : ∀ x ∈ S, x ∈ P.refs)
    (hT : ∀ y ∈ T, y ∈ P.refs) (ℓ : ℕ) : Q.Ans G S T ℓ ↔ P.Ans (reduct r G) S T ℓ :=
  RouteP.congr_on (L := G.leaves) hG.edges
    (fun _ ha => exists_congr fun x => and_congr_right fun hx => h.den (owner_mem hG ha) (hS x hx))
    (fun _ ha => exists_congr fun x => and_congr_right fun hx => h.den (owner_mem hG ha) (hT x hx))

theorem Adds.cover (h : Adds Q P r)
    (hold : ∀ o, P.isHolder o = true → Q.isHolder o = true ∧ (Q.isPoint o = true → P.isPoint o = true))
    (hnew : ∀ x ∈ Q.refs, x ∉ Q.unsettled → x ∈ P.refs ∧ x ∉ P.unsettled) {G : Comp} (hG : P.Completes G) :
    Q.Completes G := by
  have mem {a} (ha : a ∈ G.leaves) o (ho : G.owner a = some o) := h.sub o (owner_mem hG ha o ho)
  have fix {a} (ha : a ∈ G.leaves) : (G.owner a).bind r = G.owner a := by
    cases ho : G.owner a with
    | none => rfl
    | some o => exact h.old o (owner_mem hG ha o ho)
  have den {x a} (ha : a ∈ G.leaves) (hx : x ∈ P.refs) : Q.den G x a ↔ P.den G x a := by
    rw [den_iff_upsO, den_iff_upsO, h.upsO (mem ha) hx, fix ha]
  refine ⟨hG.edges, fun a ha o ho => ?_, fun x hx hu => ?_, fun e he => ?_, fun e he => ?_⟩
  · obtain ⟨h1, h2⟩ := hG.own a ha o ho
    exact ⟨(hold o h1).1, fun hp => h2 ((hold o h1).2 hp)⟩
  · obtain ⟨hx, hu⟩ := hnew x hx hu
    obtain ⟨a, ha, hd⟩ := hG.pres x hx hu
    exact ⟨a, ha, (den ha hx).2 hd⟩
  · obtain ⟨l1, l2⟩ := hG.edges e he
    rw [h.lic (mem l1) (mem l2), fix l1, fix l2]; exact hG.lic e he
  · rw [h.claims.2.1] at he
    obtain ⟨f, hf, h1, h2⟩ := hG.kn e he
    have m := mentions_edge h.ment (.inl he)
    exact ⟨f, hf, (den (hG.edges f hf).1 m.1).2 h1, (den (hG.edges f hf).2 m.2).2 h2⟩

theorem Adds.fieldA_eq (h : Adds Q P r) (hred : ∀ G, Q.Completes G → P.Completes (reduct r G))
    (hcov : ∀ G, P.Completes G → Q.Completes G) {S T : List ℕ} (hS : ∀ x ∈ S, x ∈ P.refs)
    (hT : ∀ y ∈ T, y ∈ P.refs) (ℓ : ℕ) : Q.fieldA S T ℓ = P.fieldA S T ℓ := by
  refine Set.Subset.antisymm (fun b ⟨G, hG, hb⟩ => ⟨_, hred G hG, (h.ans hG hS hT ℓ).symm.trans hb⟩)
    fun b ⟨G, hG, hb⟩ => ⟨G, hcov G hG, Iff.trans ?_ hb⟩
  rw [h.ans (hcov G hG) hS hT ℓ]
  refine RouteP.congr_on (L := G.leaves) hG.edges ?_ ?_ <;>
    refine fun a ha => exists_congr fun x => and_congr_right fun _ => ?_ <;>
    · rw [den_iff_upsO, den_iff_upsO]
      show x ∈ P.upsO ((G.owner a).bind r) ↔ _
      cases ho : G.owner a with
      | none => rfl
      | some o => rw [Option.bind_some, h.old o (owner_mem hG ha o ho)]

end

section
variable {P : Pres} {w x : ℕ} {parts : List ℕ} {opn present : Bool}

theorem expose_adds (h : ExposeOK P w parts) : Adds (P.expose w parts opn present) P (some ∘ rd w parts) where
  ment := h.ment
  claims := ⟨rfl, rfl, rfl, rfl⟩
  sub o ho := by simp [ho]
  old o ho := congrArg some (if_neg fun hp => h.fresh o hp ho)
  ups o ho x hx := mem_ups_expose h (by simpa using ho) hx

private theorem rx_eq (oa : Option ℕ) : rx x oa = oa.bind fun o => if o = x then none else some o := by
  cases oa <;> simp [rx]

theorem introduce_adds (h : P.introB x = true) : Adds (P.introduce x) P fun o => if o = x then none else some o where
  ment := (introB_spec h).2.1
  claims := ⟨rfl, rfl, rfl, rfl⟩
  sub o ho := by simp [introduce, ho]
  old o ho := if_neg fun e : o = x => (introB_spec h).1 (e ▸ ho)
  ups o ho y hy := by
    have := mem_upsO_introduce h (oa := some o) (by simpa [introduce] using ho) hy
    rwa [rx_eq] at this

open Organization.Redescription.Gen

/-- Exposure is a coarsening of the exposed presentation. -/
def exposeCoarsening {w : ℕ} {parts : List ℕ} {opn present : Bool} (h : ExposeOK P w parts) :
    Coarsening (P.expose w parts opn present) P where
  cmap := rd w parts
  holder o ho := by
    by_cases hp : o ∈ parts
    · simp [rd, hp, isHolder, isPoint, h.w_ref, h.w_open]
    · have hr : o ∈ P.refs := by simpa [hp] using mem_refs_of_isHolder _ ho
      simp only [rd, hp, ite_false]
      rw [← isHolder_expose_old h hr, isPoint_expose_old h hr]; exact ⟨ho, fun h => ⟨h, trivial⟩⟩
  ups o ho x hx := (mem_ups_expose h (by simpa using mem_refs_of_isHolder _ ho) hx).symm
  pres x hx hu := by
    have : x ∉ parts := fun hp => h.fresh x hp hx
    cases present <;> simp [hu, hx, this]
  lic oa oc ha hc hl := by
    rwa [← Form.Pres.lic_expose h (by simpa using fun o e => mem_refs_of_isHolder _ (ha o e))
      (by simpa using fun o e => mem_refs_of_isHolder _ (hc o e))]
  kn e he := ⟨he, mentions_edge h.ment (.inl he)⟩

theorem introduce_not_coarsening (h : P.introB x = true) : IsEmpty (Coarsening (P.introduce x) P) := by
  refine ⟨fun K => ?_⟩
  have hx : (P.introduce x).isHolder x = true := by simp [isHolder, introduce]
  have hr := mem_refs_of_isHolder _ (K.holder x hx).1
  have := (K.ups x hx _ hr).1 (by simp [Pres.ups, upsF]; cases P.refs.length <;> simp [upsF])
  rw [ups_introduce_new h, List.mem_singleton] at this
  exact (introB_spec h).1 (this ▸ hr)

end

end Cascade.Form.Pres
