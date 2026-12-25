import Reduce.Prepare

/-!
# Endpoint regions of a quantified argument

`Reduce.region` gives a bound variable every allowed blob.  If the qualification of the quantifier confines the variable
to a list of descriptions, the union of their candidate regions is enough: in an admissible interpretation over an
acyclic organization, one settled cone between two such unions has the link meaning at every pair of descriptions taken
from the two lists (`linkSem_iff_viewSem`).

Such a list can be computed from the qualification: drop the descriptions at which the known literals make it false
(`confine`, `mem_confine`).  The link formula built on the narrower view then has the meaning of the supplied link under
either quantifier (`quantified_link`), and its size is at most `Reduce.planBound` of that view
(`Reduce.planFml_size_le`).
-/

set_option autoImplicit false

namespace Cascade.Ops.QualifiedRegions

open Prep Reduce

/-- The allowed blobs that hold a candidate referent of some description in `D`. -/
def regionOf (I : Input) (dm : Descent) (D : List ℕ) : List (Fin I.org.n) :=
  (ends I.org dm).filter fun a => D.any fun d => decide (a ∈ region I dm (.d d))

theorem mem_regionOf {I : Input} {dm : Descent} {D : List ℕ} {a : Fin I.org.n} :
    a ∈ regionOf I dm D ↔ ∃ d ∈ D, a ∈ region I dm (.d d) := by
  simp only [regionOf, List.mem_filter, List.any_eq_true, decide_eq_true_eq, and_iff_right_iff_imp]
  rintro ⟨d, -, h⟩
  exact (List.mem_filter.1 h).1

/-- The settled cone between the regions of two lists of descriptions. -/
def view (I : Input) (edges : List GEdge) (ℓ : ℕ) (dm : Descent) (D E : List ℕ) : View I.org :=
  ⟨cone I.org.n (ctxEdges (known I) (dm.edgesOf I.org edges)) (regionOf I dm D) (regionOf I dm E) ℓ,
    ℓ, regionOf I dm D, regionOf I dm E⟩

theorem linkSem_iff_viewSem {I : Input} {W : World} (hW : Admissible I W) (hc : I.org.H.acyclicCheck = true)
    (edges : List GEdge) (ℓ : ℕ) (dm : Descent) {D E : List ℕ} {x y : ℕ} (hx : x ∈ D) (hy : y ∈ E) :
    LinkSem edges ℓ dm I W x y ↔ ViewSem I.org (view I edges ℓ dm D E) W x y := by
  have allows {D a} (h : a ∈ regionOf I dm D) : dm.Allows I.org a := by
    obtain ⟨d, -, h⟩ := mem_regionOf.1 h
    exact allows_of_mem_region h
  constructor
  · rintro ⟨b, c, hb, hc', a, z, haA, hzA, hcb, hcc, k, hk1, hk2, hw⟩
    have ha := mem_regionOf.2 ⟨x, hx, mem_region_of hW hc dm (.d x) [] hb haA hcb⟩
    have hz := mem_regionOf.2 ⟨y, hy, mem_region_of hW hc dm (.d y) [] hc' hzA hcc⟩
    exact ⟨b, c, hb, hc', a, ha, z, hz, hcb, hcc, k, hk1, hk2,
      (gwalk_cone_iff ha hz hk2).2 ((gwalk_ctx_iff (known_sound hW)).2 hw)⟩
  · rintro ⟨b, c, hb, hc', a, ha, z, hz, hcb, hcc, k, hk1, hk2, hw⟩
    exact ⟨b, c, hb, hc', a, z, allows ha, allows hz, hcb, hcc, k, hk1, hk2,
      (gwalk_ctx_iff (known_sound hW)).1 ((gwalk_cone_iff ha hz hk2).1 hw)⟩

/-- The value the literals `K` settle for a formula at an assignment, reading attribute atoms and connectives only;
other atoms are left unsettled. -/
def value (K : List Lit) (env : List ℕ) : Fml → Option Bool
  | .tt => some true
  | .ff => some false
  | .attrIs a t v => gEval3 K (.attr a (t.eval env) v)
  | .not p => (value K env p).map (!·)
  | .and p q => and3 (value K env p) (value K env q)
  | .or p q => or3 (value K env p) (value K env q)
  | _ => none

theorem value_sound {K : List Lit} {W : World} (hK : ∀ l ∈ K, l.Holds W) (I : Input) (L : List Law) (env : List ℕ) :
    ∀ φ, Settles (value K env φ) (fsem I W L env φ) := by
  intro φ
  induction φ with
  | tt => simp [value, Settles, fsem]
  | ff => simp [value, Settles, fsem]
  | attrIs a t v => simpa only [value, fsem] using! gEval3_sound hK (.attr a (t.eval env) v)
  | not p ih =>
    intro b hb
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hb
    rw [fsem_not, ih c hc]; cases c <;> simp
  | and p q ihp ihq => rw [fsem_and]; exact settles_and3 ihp ihq
  | or p q ihp ihq => rw [fsem_or]; exact settles_or3 ihp ihq
  | _ => intro b hb; cases hb

/-- The declared descriptions at which the literals `K` do not make the qualification `κ` false. -/
def confine (I : Input) (K : List Lit) (env : List ℕ) (κ : Fml) : List ℕ :=
  (List.range I.nDesc).filter fun x => value K (x :: env) κ != some false

theorem mem_confine {I : Input} {K : List Lit} {W : World} (hK : ∀ l ∈ K, l.Holds W) {L : List Law} {env : List ℕ}
    {κ : Fml} {x : ℕ} (hx : x < I.nDesc) (h : fsem I W L (x :: env) κ) : x ∈ confine I K env κ := by
  refine List.mem_filter.2 ⟨List.mem_range.2 hx, bne_iff_ne.2 fun e => ?_⟩
  exact settles_false (value_sound hK I L (x :: env) κ) e h

/-- The link formula on the view whose sources are confined by the qualification and whose target is `d`. -/
def linkFml (I : Input) (edges : List GEdge) (ℓ : ℕ) (dm : Descent) (env : List ℕ) (κ : Fml) (d : ℕ) : Fml :=
  let V := view I edges ℓ dm (confine I (known I) env κ) [d]
  planFml I.org V (.v 0) (.d d) (choosePlan I.org V)

theorem quantified_link {I : Input} {W : World} (hW : Admissible I W) (hc : I.org.H.acyclicCheck = true)
    (L : List Law) (env : List ℕ) (edges : List GEdge) (ℓ : ℕ) (dm : Descent) (κ : Fml) (d : ℕ) :
    (fsem I W L env (.someQ κ (linkFml I edges ℓ dm env κ d)) ↔
      ∃ x < I.nDesc, fsem I W L (x :: env) κ ∧ LinkSem edges ℓ dm I W x d) ∧
    (fsem I W L env (.allQ κ (linkFml I edges ℓ dm env κ d)) ↔
      ∀ x < I.nDesc, fsem I W L (x :: env) κ → LinkSem edges ℓ dm I W x d) := by
  have key x (hx : x < I.nDesc) (h : fsem I W L (x :: env) κ) :
      fsem I W L (x :: env) (linkFml I edges ℓ dm env κ d) ↔ LinkSem edges ℓ dm I W x d :=
    (planFml_correct I _ _ (choosePlan_ok _ _) W L (x :: env) (.v 0) (.d d)).trans
      (linkSem_iff_viewSem hW hc edges ℓ dm (mem_confine (known_sound hW) hx h) (List.mem_singleton_self d)).symm
  rw [fsem_someQ, fsem_allQ]
  exact ⟨exists_congr fun x => and_congr_right fun hx => and_congr_right fun h => key x hx h,
    forall₂_congr fun x hx => forall_congr' fun h => key x hx h⟩

end Cascade.Ops.QualifiedRegions
