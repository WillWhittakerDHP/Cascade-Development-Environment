import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Attribution
import RECOVERIES.«gen9-recovery».historical.«gen9-final-lean».CascadeGen9.Books.I.Grain

/-!
# Book I · Coarse attribution usable by a second inference (1March06, Inquiry D)

STATUS: 1March06 development candidate, additive to r6, proposed, not seated. Imports
`Attribution` and `Grain`; neither is modified.

## Question

r6 proves that a coarse answer can be read off fine possibilities through a grain map
(`Attribution.attributedOn_coarse_of_cands_fiber`), but only as an entailed map-readout, not as an
attribution in a coarse setting that another inference can consume (r6 handoff, item 7). Under
what conditions does a settled coarse answer become a valid attribution premise at the coarser
grain, and what must that premise expose?

## Account

* **The coarse setting.** For a grain map `π : S.Cand → K` that is a *function* (each fine
  candidate belongs to exactly one coarse whole at this grain; a premise to be justified per use),
  `coarsen S π` is an `AttributionSetting` with candidates `K`. A coarse candidate is eligible
  (supported) when some fine candidate mapping to it is. Each fine possibility pushes forward
  (`Possibility.push`), and so does each family (`pushF`). No account is invented: the coarse
  family is exactly the image.
* **What the coarse premise exposes** (`coarse_attributedOn_iff`). The coarse attribution of `o`
  to `k` holds exactly when the fine family is inhabited, *covers* `o`, and every *alternative*
  fine candidate lies in the fiber of `k`. Coverage, alternatives and scope (the fiber) are the
  consumer's checkable conditions; the conclusion alone is not.
  Coarse candidates are the image of fine candidates (`cands_pushF`), and coverage is unchanged
  (`covered_pushF`).
* **Consumed by a second inference** (`coarse_transfer`): the r6 `transfer_of_attributedOn`
  applies verbatim in the coarse setting, given a coarse-grain law.
* **Two-stage composition** (`two_stage_iff`): constituent → subassembly → whole gives the same
  coarse attribution as the composite map. The composition is associative for the attribution
  query. The whole can be settled while the subassembly and the constituent stay open
  (`whole_settled_parts_open`).
* **Overlap needs a relation.** For a correspondence `R : S.Cand → K → Prop` (a part may lie in
  several wholes), "the bearer lies within `k`" (`WithinOn`) is characterized in the same three
  terms (`withinOn_iff`). It can hold for two different wholes at once (`overlap_two_wholes`),
  while coarse attribution through any function is unique; so no single-valued grain map
  represents it (`no_function_represents_overlap`). What changes: the coarse alternatives become a
  set of wholes per fine candidate, and "attributed to `k`" becomes "within `k`", which is not
  exclusive.
* **Projection is sound in one direction.** A fine route projects to a coarse route
  (`route_projects`); the converse fails (r6 `Grain.projected_join`). Projection composes
  (`map_map`). An apparent join at a coarse label is warranted by a shared witness or a fine
  internal route between the two contacts (`join_of_witness`), and r6 `Grain.join_repaired`
  exhibits the second.

No axiom, `sorry` or placeholder is used.
-/

universe u v

namespace CascadeGen9.BookI.Coarse

open Cascade.QuestionStatus CascadeGen9.BookI.Attribution CascadeGen9.BookI.OneStep

variable {S : AttributionSetting}

/-! ## §1 The coarse setting -/

/-- The coarse setting along a function `π`. -/
abbrev coarsen (S : AttributionSetting) {K : Type} (π : S.Cand → K) : AttributionSetting where
  Occ := S.Occ
  Content := S.Content
  content := S.content
  Cand := K
  Eligible o k := ∃ c, S.Eligible o c ∧ π c = k
  World := S.World
  Supports w o k := ∃ c, S.Supports w o c ∧ π c = k

variable {K : Type}

/-- Push a fine possibility forward. -/
def Possibility.push (π : S.Cand → K) (ω : Possibility S) : Possibility (coarsen S π) where
  world := ω.world
  subject o := (ω.subject o).map π
  eligible o k h := by
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨c, ω.eligible o c hc, rfl⟩
  supported o k h := by
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨c, ω.supported o c hc, rfl⟩

/-- Push a family forward: its image. -/
def pushF (π : S.Cand → K) (F : Family S) : Family (coarsen S π) :=
  fun ω' => ∃ ω, F ω ∧ Possibility.push π ω = ω'

theorem pushF_inhabited {π : S.Cand → K} {F : Family S} :
    (∃ ω', pushF π F ω') ↔ ∃ ω, F ω :=
  ⟨fun ⟨_, ω, hω, _⟩ => ⟨ω, hω⟩, fun ⟨ω, hω⟩ => ⟨_, ω, hω, rfl⟩⟩

theorem covered_pushF {π : S.Cand → K} {F : Family S} {o : S.Occ} :
    Covered (pushF π F) o ↔ Covered F o := by
  constructor
  · intro h ω hω
    have := h _ ⟨ω, hω, rfl⟩
    have h' : (Option.map π (ω.subject o)).isSome = true := this
    cases hs : ω.subject o with
    | none => rw [hs] at h'; exact absurd h' (by simp)
    | some c => rfl
  · rintro h _ ⟨ω, hω, rfl⟩
    show (Option.map π (ω.subject o)).isSome = true
    rw [Option.isSome_map]; exact h ω hω

theorem cands_pushF {π : S.Cand → K} {F : Family S} {o : S.Occ} :
    Cands (pushF π F) o = π '' Cands F o := by
  ext k; constructor
  · rintro ⟨_, ⟨ω, hω, rfl⟩, h⟩
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨c, ⟨ω, hω, hc⟩, rfl⟩
  · rintro ⟨c, ⟨ω, hω, hc⟩, rfl⟩
    exact ⟨_, ⟨ω, hω, rfl⟩, by show Option.map π (ω.subject o) = some (π c); rw [hc]; rfl⟩

/-- **What a usable coarse attribution exposes.** -/
theorem coarse_attributedOn_iff {π : S.Cand → K} {F : Family S} {o : S.Occ} {k : K} :
    AttributedOn (pushF π F) o k ↔
      (∃ ω, F ω) ∧ Covered F o ∧ Cands F o ⊆ π ⁻¹' {k} := by
  constructor
  · intro h
    refine ⟨pushF_inhabited.1 h.1, fun ω hω => ?_, fun c ⟨ω, hω, hc⟩ => ?_⟩
    · have := h.2 _ ⟨ω, hω, rfl⟩
      simp only [Possibility.push] at this
      exact Option.isSome_iff_exists.2 (by
        obtain ⟨c, hc, -⟩ := Option.map_eq_some_iff.1 this; exact ⟨c, hc⟩)
    · have := h.2 _ ⟨ω, hω, rfl⟩
      have h2 : Option.map π (ω.subject o) = some k := this
      rw [hc] at h2
      exact Option.some.inj h2
  · rintro ⟨hne, hcov, hfib⟩
    refine ⟨pushF_inhabited.2 hne, ?_⟩
    rintro _ ⟨ω, hω, rfl⟩
    exact attributedOn_coarse_of_cands_fiber π hne hcov hfib |>.2 ω hω

/-- **The coarse attribution is consumed by the r6 transfer theorem**, given a coarse-grain law. -/
theorem coarse_transfer {A : Type} {π : S.Cand → K} {F : Family S} {o : S.Occ} {k : K}
    {Q : S.World → K → A} {Law : S.Content → A → Prop}
    (h : AttributedOn (pushF π F) o k)
    (hlaw : LawHolds (S := coarsen S π) (pushF π F) Q Law) :
    Entailed (pushF π F) (TransferTo (S := coarsen S π) Q Law o k) :=
  transfer_of_attributedOn h hlaw

/-! ## §2 Two stages -/

/-- **Two-stage composition gives the composite attribution.** -/
theorem two_stage_iff {K₂ : Type} {π₁ : S.Cand → K} {π₂ : K → K₂} {F : Family S} {o : S.Occ}
    {k : K₂} :
    AttributedOn (S := coarsen (coarsen S π₁) π₂) (pushF π₂ (pushF π₁ F)) o k ↔
      AttributedOn (pushF (π₂ ∘ π₁) F) o k := by
  rw [coarse_attributedOn_iff (S := coarsen S π₁) (K := K₂) (π := π₂),
    coarse_attributedOn_iff (π := π₂ ∘ π₁),
    pushF_inhabited (S := S) (π := π₁), covered_pushF (S := S) (π := π₁), cands_pushF (S := S) (π := π₁)]
  constructor
  · rintro ⟨hne, hcov, hfib⟩
    exact ⟨hne, hcov, fun c hc => hfib ⟨c, hc, rfl⟩⟩
  · rintro ⟨hne, hcov, hfib⟩
    exact ⟨hne, hcov, by rintro _ ⟨c, hc, rfl⟩; exact hfib hc⟩

/-- Control setting: three constituents; `0, 1` in subassembly `false`, `2` in subassembly `true`;
both subassemblies in one whole. -/
abbrev S3 : AttributionSetting where
  Occ := Unit
  Content := Unit
  content := fun _ => ()
  Cand := Fin 3
  Eligible := fun _ _ => True
  World := Fin 3
  Supports := fun _ _ _ => True

def p3 (c : Fin 3) : Possibility S3 := ⟨c, fun _ => some c, fun _ _ _ => trivial, fun _ _ _ => trivial⟩

def sub3 : Fin 3 → Bool := fun c => decide (c = 2)

/-- **Whole settled, subassembly and constituent open.** On accounts with constituent `0` or `2`,
the two-stage whole is attributed, the subassembly is open, and no constituent is attributed. On
accounts with constituent `0` or `1`, the subassembly `false` is attributed and the constituent is
open. -/
theorem whole_settled_parts_open :
    let F : Family S3 := fun ω => ω = p3 0 ∨ ω = p3 2
    let G : Family S3 := fun ω => ω = p3 0 ∨ ω = p3 1
    let toW : Bool → Unit := fun _ => ()
    AttributedOn (S := coarsen (coarsen S3 sub3) toW) (pushF toW (pushF sub3 F)) () () ∧
      (∀ b, ¬ AttributedOn (pushF sub3 F) () b) ∧ (∀ c, ¬ AttributedOn F () c) ∧
      AttributedOn (pushF sub3 G) () false ∧ (∀ c, ¬ AttributedOn G () c) := by
  intro F G toW
  have covF : Covered F () := by rintro ω (rfl | rfl) <;> rfl
  have covG : Covered G () := by rintro ω (rfl | rfl) <;> rfl
  refine ⟨?_, fun b h => ?_, fun c h => ?_, ?_, fun c h => ?_⟩
  · rw [two_stage_iff, coarse_attributedOn_iff]
    exact ⟨⟨_, Or.inl rfl⟩, covF, fun _ _ => rfl⟩
  · obtain ⟨-, -, hfib⟩ := coarse_attributedOn_iff.1 h
    have h0 := hfib ⟨_, Or.inl rfl, rfl⟩
    have h2 := hfib ⟨_, Or.inr rfl, rfl⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, sub3] at h0 h2
    rw [← h0] at h2; exact absurd h2 (by decide)
  · have h0 := h.2 _ (Or.inl rfl); have h2 := h.2 _ (Or.inr rfl)
    simp only [p3, Option.some.injEq] at h0 h2; rw [← h0] at h2; exact absurd h2 (by decide)
  · rw [coarse_attributedOn_iff]
    refine ⟨⟨_, Or.inl rfl⟩, covG, ?_⟩
    rintro c ⟨ω, (rfl | rfl), hc⟩ <;> simp only [p3, Option.some.injEq] at hc <;> subst hc <;> rfl
  · have h0 := h.2 _ (Or.inl rfl); have h1 := h.2 _ (Or.inr rfl)
    simp only [p3, Option.some.injEq] at h0 h1; rw [← h0] at h1; exact absurd h1 (by decide)

/-! ## §3 Overlapping wholes need a relation -/

/-- The bearer of `o` lies within whole `k` under a correspondence `R`. -/
def WithinOn (R : S.Cand → K → Prop) (F : Family S) (o : S.Occ) (k : K) : Prop :=
  Entailed F (fun ω => ∃ c, ω.subject o = some c ∧ R c k)

theorem withinOn_iff {R : S.Cand → K → Prop} {F : Family S} {o : S.Occ} {k : K} :
    WithinOn R F o k ↔ (∃ ω, F ω) ∧ Covered F o ∧ ∀ c ∈ Cands F o, R c k := by
  constructor
  · intro h
    refine ⟨h.1, fun ω hω => ?_, fun c ⟨ω, hω, hc⟩ => ?_⟩
    · obtain ⟨c, hc, -⟩ := h.2 ω hω; exact Option.isSome_iff_exists.2 ⟨c, hc⟩
    · obtain ⟨c', hc', hr⟩ := h.2 ω hω; rw [hc] at hc'; cases hc'; exact hr
  · rintro ⟨hne, hcov, hR⟩
    refine ⟨hne, fun ω hω => ?_⟩
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (hcov ω hω)
    exact ⟨c, hc, hR c ⟨ω, hω, hc⟩⟩

/-- A function grain map is the special case `R c k ↔ π c = k`. -/
theorem withinOn_graph {π : S.Cand → K} {F : Family S} {o : S.Occ} {k : K} :
    WithinOn (fun c k => π c = k) F o k ↔ AttributedOn (pushF π F) o k := by
  rw [withinOn_iff, coarse_attributedOn_iff]
  exact and_congr_right fun _ => and_congr_right fun _ => ⟨fun h c hc => h c hc, fun h c hc => h hc⟩

/-- Overlap: constituent `1` lies in both wholes. -/
def ovR : Fin 3 → Bool → Prop
  | 0, b => b = false
  | 1, _ => True
  | 2, b => b = true

/-- **Two wholes at once.** With the bearer settled to the shared constituent, it lies within both
overlapping wholes. -/
theorem overlap_two_wholes :
    let F : Family S3 := fun ω => ω = p3 1
    WithinOn ovR F () false ∧ WithinOn ovR F () true := by
  intro F
  constructor <;> exact withinOn_iff.2 ⟨⟨_, rfl⟩, by rintro ω rfl; rfl, by
    rintro c ⟨ω, rfl, hc⟩; simp only [p3, Option.some.injEq] at hc; subst hc; trivial⟩

/-- **No single-valued grain map represents the overlap.** -/
theorem no_function_represents_overlap :
    let F : Family S3 := fun ω => ω = p3 1
    ¬ ∃ π : Fin 3 → Bool, ∀ k, WithinOn ovR F () k ↔ AttributedOn (pushF π F) () k := by
  intro F ⟨π, hπ⟩
  have h1 := (hπ false).1 overlap_two_wholes.1
  have h2 := (hπ true).1 overlap_two_wholes.2
  exact Bool.false_ne_true (AttributedOn.unique h1 h2)

/-! ## §4 Routes across grains -/

section Routes

variable {C : Type u} {B : Type v}

/-- **A fine route projects to a coarse route** (the sound direction). -/
theorem route_projects {s : C → C → Prop} (π : C → B) {a b : C} (h : Route s a b) :
    Relation.TransGen (Relation.Map s π π) (π a) (π b) := by
  induction h with
  | single hab => exact .single ⟨_, _, hab, rfl, rfl⟩
  | tail _ hbc ih => exact .tail ih ⟨_, _, hbc, rfl, rfl⟩

/-- **Projection composes.** -/
theorem map_map {D : Type u} (s : C → C → Prop) (π₁ : C → B) (π₂ : B → D) :
    Relation.Map (Relation.Map s π₁ π₁) π₂ π₂ = Relation.Map s (π₂ ∘ π₁) (π₂ ∘ π₁) := by
  funext x y
  apply propext
  constructor
  · rintro ⟨_, _, ⟨a, b, hab, rfl, rfl⟩, rfl, rfl⟩; exact ⟨a, b, hab, rfl, rfl⟩
  · rintro ⟨a, b, hab, rfl, rfl⟩; exact ⟨_, _, ⟨a, b, hab, rfl, rfl⟩, rfl, rfl⟩

/-- **What warrants an apparent join.** Contacts `x → h` and `h' → y` at one coarse label give a
fine route `x → y` when the two contacts are the same member, or a fine route joins them. -/
theorem join_of_witness {s : C → C → Prop} {x h h' y : C} (h1 : s x h) (h2 : s h' y)
    (hw : h = h' ∨ Route s h h') : Route s x y := by
  rcases hw with rfl | hr
  · exact (Relation.TransGen.single h1).tail h2
  · exact ((Relation.TransGen.single h1).trans hr).tail h2

end Routes

end CascadeGen9.BookI.Coarse
