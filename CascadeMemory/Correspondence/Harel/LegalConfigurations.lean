import Organization.ProductMeaning

/-!
# Legal configurations against tag meanings

A legal configuration (Harel–Naamad) of a finite hierarchy is a set of nodes; a tag meaning is a value of the root when
each atomic blob means its own name.  `Faithful` says that taking atomic members makes the two correspond one to one;
flattening is then injective on the values (`Faithful.injOn_toSVal`).  In a `Regular` presentation this holds exactly
when no two subnodes of an unpartitioned node below the root have values with the same entries
(`Regular.faithful_iff`), and the correspondence with flattened values has the same criterion
(`Regular.flattened_iff`).  There every legal configuration has a value and every value a configuration
(`Regular.exists_value`, `Regular.exists_config`), and if every value has only one configuration the criterion holds
(`Regular.separated_of_unique`).  Acyclic hierarchies without sharing and with one subnode per orthogonal component are
`Faithful` (`faithful_of_unshared`).  A presentation can be `Faithful` without being `Regular`
(`faithful_not_regular`).
-/

set_option autoImplicit false

namespace Cascade.Correspondence.Harel.LegalConfigurations

open Cascade FinHigraph

variable {n : ℕ} (H : FinHigraph n)

/-- `S` is a legal configuration below `r`: it holds `r`, exactly one immediate subnode of each unpartitioned compound
member and all those of each partitioned member, and every other member is an immediate subnode of a member. -/
def LegalAt (r : Fin n) (S : Finset (Fin n)) : Prop :=
  r ∈ S ∧
  (∀ x ∈ S, H.sub x ≠ [] → H.partitioned x = false → ∃ y ∈ H.sub x, ∀ z ∈ H.sub x, z ∈ S ↔ z = y) ∧
  (∀ x ∈ S, H.partitioned x = true → ∀ y ∈ H.sub x, y ∈ S) ∧
  ∀ y ∈ S, y ≠ r → ∃ x ∈ S, y ∈ H.sub x

instance (r : Fin n) (S : Finset (Fin n)) : Decidable (LegalAt H r S) := by
  unfold LegalAt; exact @instDecidableAnd _ _ _ (@instDecidableAnd _ _ _ (@instDecidableAnd _ _ _ _))

/-- The value `v` has as entries exactly the atomic members of `S`. -/
def Matches (S : Finset (Fin n)) (v : Value (Fin n)) : Prop := ∀ a, a ∈ entries v ↔ a ∈ S ∧ H.sub a = []

/-- Taking atomic members is a one-to-one correspondence between the legal configurations below `r` and the tag
meanings of `r`. -/
def Faithful (r : Fin n) : Prop :=
  (∀ S, LegalAt H r S → ∃! v, OrdMeans H (fun x => [x]) r v ∧ Matches H S v) ∧
  ∀ v, OrdMeans H (fun x => [x]) r v → ∃! S, LegalAt H r S ∧ Matches H S v

variable {H}

theorem Faithful.injOn_toSVal {r : Fin n} (h : Faithful H r) :
    Set.InjOn toSVal {v | OrdMeans H (fun x => [x]) r v} := by
  intro v hv w hw e
  obtain ⟨S, ⟨hS, m⟩, -⟩ := h.2 v hv
  refine (h.1 S hS).unique ⟨hv, m⟩ ⟨hw, fun a => ?_⟩
  rw [← sval_entries_toSVal, ← e, sval_entries_toSVal]; exact m a

theorem matches_insert {x : Fin n} {T : Finset (Fin n)} {v : Value (Fin n)} (h0 : H.sub x ≠ []) :
    Matches H (insert x T) v ↔ Matches H T v := by
  refine forall_congr' fun a => iff_congr Iff.rfl (and_congr_left fun ha => ?_)
  simp [show a ≠ x from fun e => h0 (e ▸ ha)]

theorem mem_entries_tup {x a : Fin n} (g : ℕ → Value (Fin n)) :
    a ∈ entries (.tup ((H.labels x).map g)) ↔ ∃ y ∈ H.sub x, a ∈ entries (g (H.comp x y)) := by
  simp [entries, mem_entriesList_map, labels]

theorem entries_nonempty {x : Fin n} {v : Value (Fin n)} (h : OrdMeans H (fun x => [x]) x v) :
    (entries v).Nonempty := by
  induction h using OrdMeans.rec (motive_2 := fun _ cs vs _ => cs ≠ [] → (entriesList vs).Nonempty) with
  | atom => exact ⟨_, rfl⟩
  | union _ _ _ _ ih => exact ih
  | @prod x _ hp _ ih => exact ih fun e => by simp [partitioned, e] at hp
  | nil => contradiction
  | cons _ _ _ ih _ => exact ih.mono Set.subset_union_left

/-- Acyclic, with one subnode per orthogonal component, disjoint components, and no immediate subnode below another. -/
structure Regular (H : FinHigraph n) : Prop where
  acyclic : H.Acyclic
  single : ∀ x, H.partitioned x = true → ∀ y ∈ H.sub x, ∀ z ∈ H.sub x, H.comp x y = H.comp x z → y = z
  disjoint : H.disjointStar = true
  immediate : ∀ x, ∀ y ∈ H.sub x, ∀ z ∈ H.sub x, H.SubStar y z → y = z

namespace Regular

variable (R : Regular H)
include R

theorem wf : WellFounded H.SubPlus :=
  haveI : IsTrans _ H.SubPlus := ⟨fun _ _ _ => Relation.TransGen.trans⟩
  haveI : Std.Irrefl H.SubPlus := ⟨R.acyclic⟩
  Finite.wellFounded_of_trans_of_irrefl _

theorem wf' : WellFounded (flip H.SubPlus) :=
  haveI : IsTrans _ (flip H.SubPlus) := ⟨fun _ _ _ h k => Relation.TransGen.trans k h⟩
  haveI : Std.Irrefl (flip H.SubPlus) := ⟨R.acyclic⟩
  Finite.wellFounded_of_trans_of_irrefl _

theorem not_star {x y : Fin n} (hy : y ∈ H.sub x) : ¬ H.SubStar y x := fun h =>
  R.acyclic x (Relation.TransGen.head' hy h)

theorem apart {x y z a : Fin n} (hp : H.partitioned x = true) (hy : y ∈ H.sub x) (hz : z ∈ H.sub x)
    (ha : H.SubStar y a) (hb : H.SubStar z a) : y = z := by
  by_contra hne
  have h := R.disjoint
  simp only [disjointStar, decide_eq_true_eq] at h
  have hc := H.check_of_acyclic R.acyclic
  exact h x y hy z hz (fun e => hne (R.single x hp y hy z hz e)) a ((H.subStar_iff_mem_desc hc _ _).1 ha)
    ((H.subStar_iff_mem_desc hc _ _).1 hb)

theorem below {x : Fin n} {S : Finset (Fin n)} (h : LegalAt H x S) : ∀ y ∈ S, H.SubStar x y := by
  intro y
  induction y using R.wf.induction with
  | _ y ih =>
    intro hy
    by_cases e : y = x
    · subst e; exact .refl
    · obtain ⟨p, hp, hyp⟩ := h.2.2.2 y hy e
      exact (ih p (.single hyp) hp).tail hyp

theorem notMem {x y : Fin n} {S : Finset (Fin n)} (hy : y ∈ H.sub x) (h : LegalAt H y S) : x ∉ S :=
  fun hx => R.not_star hy (R.below h x hx)

theorem union_mpr {x y : Fin n} {T : Finset (Fin n)} (hp : H.partitioned x = false) (hy : y ∈ H.sub x)
    (h : LegalAt H y T) : LegalAt H x (insert x T) := by
  have hx := R.notMem hy h
  have hsub : ∀ u ∈ T, ∀ z ∈ H.sub u, z ≠ x := fun u hu z hz e =>
    R.not_star hy ((R.below h u hu).tail (e ▸ hz))
  refine ⟨by simp, fun u hu hne hpu => ?_, fun u hu hpu z hz => ?_, fun u hu hne => ?_⟩
  · rcases Finset.mem_insert.1 hu with rfl | hu
    · refine ⟨y, hy, fun z hz => ?_⟩
      have : z ≠ u := fun e => R.not_star hz (e ▸ .refl)
      simp only [Finset.mem_insert, this, false_or]
      exact ⟨fun hzT => (R.immediate u y hy z hz (R.below h z hzT)).symm, fun e => e ▸ h.1⟩
    · obtain ⟨w, hw, k⟩ := h.2.1 u hu hne hpu
      exact ⟨w, hw, fun z hz => by simp [hsub u hu z hz, k z hz]⟩
  · rcases Finset.mem_insert.1 hu with rfl | hu
    · simp [hp] at hpu
    · exact Finset.mem_insert_of_mem (h.2.2.1 u hu hpu z hz)
  · have hu := (Finset.mem_insert.1 hu).resolve_left hne
    by_cases e : u = y
    · exact ⟨x, by simp, e ▸ hy⟩
    · obtain ⟨p, hpT, k⟩ := h.2.2.2 u hu e
      exact ⟨p, by simp [hpT], k⟩

theorem union_mp {x : Fin n} {S : Finset (Fin n)} (hne : H.sub x ≠ []) (hp : H.partitioned x = false)
    (h : LegalAt H x S) : ∃ y ∈ H.sub x, ∃ T, LegalAt H y T ∧ S = insert x T := by
  obtain ⟨y, hy, k⟩ := h.2.1 x h.1 hne hp
  refine ⟨y, hy, S.erase x, ⟨?_, fun u hu hne hpu => ?_, fun u hu hpu z hz => ?_, fun u hu hne => ?_⟩,
    (Finset.insert_erase h.1).symm⟩
  · exact Finset.mem_erase.2 ⟨fun e => R.not_star hy (e ▸ .refl), (k y hy).2 rfl⟩
  all_goals obtain ⟨hux, hu⟩ := Finset.mem_erase.1 hu
  · obtain ⟨w, hw, k'⟩ := h.2.1 u hu hne hpu
    refine ⟨w, hw, fun z hz => ?_⟩
    have : z ≠ x := fun e => R.not_star hz (e ▸ R.below h u hu)
    simp [this, k' z hz]
  · exact Finset.mem_erase.2 ⟨fun e => R.not_star hz (e ▸ R.below h u hu), h.2.2.1 u hu hpu z hz⟩
  · obtain ⟨p, hpS, hup⟩ := h.2.2.2 u hu hux
    exact ⟨p, Finset.mem_erase.2 ⟨fun e => hne ((k u (e ▸ hup)).1 hu), hpS⟩, hup⟩

theorem prod_mpr {x : Fin n} {f : Fin n → Finset (Fin n)} (hp : H.partitioned x = true)
    (h : ∀ y ∈ H.sub x, LegalAt H y (f y)) : LegalAt H x (insert x ((H.sub x).toFinset.biUnion f)) := by
  have mem : ∀ y ∈ H.sub x, ∀ u, H.SubStar y u →
      (u ∈ insert x ((H.sub x).toFinset.biUnion f) ↔ u ∈ f y) := by
    intro y hy u hu
    have : u ≠ x := fun e => R.not_star hy (e ▸ hu)
    simp only [Finset.mem_insert, this, false_or, Finset.mem_biUnion, List.mem_toFinset]
    exact ⟨fun ⟨z, hz, huz⟩ => R.apart hp hy hz hu (R.below (h z hz) u huz) ▸ huz, fun k => ⟨y, hy, k⟩⟩
  have cases : ∀ u ∈ insert x ((H.sub x).toFinset.biUnion f), u = x ∨ ∃ y ∈ H.sub x, u ∈ f y := by simp
  refine ⟨by simp, fun u hu hne hpu => ?_, fun u hu hpu z hz => ?_, fun u hu hne => ?_⟩
  · obtain rfl | ⟨y, hy, k⟩ := cases u hu
    · simp [hp] at hpu
    · obtain ⟨w, hw, k'⟩ := (h y hy).2.1 u k hne hpu
      exact ⟨w, hw, fun z hz => by rw [mem y hy z ((R.below (h y hy) u k).tail hz), k' z hz]⟩
  · obtain rfl | ⟨y, hy, k⟩ := cases u hu
    · exact (mem z hz z .refl).2 (h z hz).1
    · exact (mem y hy z ((R.below (h y hy) u k).tail hz)).2 ((h y hy).2.2.1 u k hpu z hz)
  · obtain ⟨y, hy, k⟩ := (cases u hu).resolve_left hne
    by_cases e : u = y
    · exact ⟨x, by simp, e ▸ hy⟩
    · obtain ⟨p, hpy, k'⟩ := (h y hy).2.2.2 u k e
      exact ⟨p, (mem y hy p (R.below (h y hy) p hpy)).2 hpy, k'⟩

open Classical in
theorem prod_mp {x y : Fin n} {S : Finset (Fin n)} (hp : H.partitioned x = true) (h : LegalAt H x S)
    (hy : y ∈ H.sub x) : LegalAt H y (S.filter (H.SubStar y)) := by
  refine ⟨by simp [h.2.2.1 x h.1 hp y hy, SubStar, Relation.ReflTransGen.refl], fun u hu hne hpu => ?_,
    fun u hu hpu z hz => ?_, fun u hu hne => ?_⟩
  all_goals obtain ⟨hu, hyu⟩ := Finset.mem_filter.1 hu
  · obtain ⟨w, hw, k⟩ := h.2.1 u hu hne hpu
    exact ⟨w, hw, fun z hz => by simp [show H.SubStar y z from hyu.tail hz, k z hz]⟩
  · exact Finset.mem_filter.2 ⟨h.2.2.1 u hu hpu z hz, hyu.tail hz⟩
  · obtain ⟨p, hpS, hup⟩ := h.2.2.2 u hu fun e => R.not_star hy (e ▸ hyu)
    refine ⟨p, Finset.mem_filter.2 ⟨hpS, ?_⟩, hup⟩
    rcases Relation.ReflTransGen.cases_head (R.below h p hpS) with rfl | ⟨z, hz, hzp⟩
    · exact absurd (R.apart hp hy hup hyu .refl).symm hne
    · exact R.apart hp hz hy (hzp.tail hup) hyu ▸ hzp

theorem means_prod_iff {x : Fin n} (hp : H.partitioned x = true) (v : Value (Fin n)) :
    OrdMeans H (fun x => [x]) x v ↔ ∃ g : ℕ → Value (Fin n), v = .tup ((H.labels x).map g) ∧
      ∀ y ∈ H.sub x, OrdMeans H (fun x => [x]) y (g (H.comp x y)) := by
  constructor
  · intro h
    rcases ordMeans_cases H _ h with ⟨h0, -⟩ | ⟨-, h0, -⟩ | ⟨-, vs, rfl, ht⟩
    · simp [H.partitioned_false_of_sub_nil h0] at hp
    · simp [hp] at h0
    · obtain ⟨g, rfl, hg⟩ := forall₂_eq_map (List.nodup_dedup _) ((ordMeansTup_iff H _ _ _).1 ht)
      refine ⟨g, rfl, fun y hy => ?_⟩
      obtain ⟨z, hz, k⟩ := hg (H.comp x y) (List.mem_dedup.2 (List.mem_map.2 ⟨y, hy, rfl⟩))
      obtain ⟨hz, e⟩ := (H.mem_component_iff x _ z).1 hz
      exact R.single x hp z hz y hy e ▸ k
  · rintro ⟨g, rfl, hg⟩
    refine .prod hp (ordMeansTup_of_forall H _ g _ fun c hc => ?_)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hc)
    exact ⟨y, (H.mem_component_iff x _ y).2 ⟨hy, rfl⟩, hg y hy⟩

theorem exists_legal (x : Fin n) : ∃ S, LegalAt H x S := by
  induction x using R.wf'.induction with
  | _ x ih =>
    by_cases h0 : H.sub x = []
    · exact ⟨{x}, by simp [LegalAt, h0, H.partitioned_false_of_sub_nil h0]⟩
    by_cases hp : H.partitioned x = true
    · have : ∀ y, ∃ T, y ∈ H.sub x → LegalAt H y T := fun y => by
        by_cases hy : y ∈ H.sub x
        · exact (ih y (.single hy)).imp fun _ h _ => h
        · exact ⟨∅, fun h => absurd h hy⟩
      choose f hf using this
      exact ⟨_, R.prod_mpr hp hf⟩
    · obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ h0
      obtain ⟨T, hT⟩ := ih y (.single hy)
      exact ⟨_, R.union_mpr (by simpa using hp) hy hT⟩

theorem exists_value (x : Fin n) : ∀ S, LegalAt H x S →
    ∃ v, OrdMeans H (fun x => [x]) x v ∧ Matches H S v := by
  classical
  induction x using R.wf'.induction with
  | _ x ih =>
    intro S hS
    by_cases h0 : H.sub x = []
    · refine ⟨.atom x, .atom h0 (by simp), fun a => ?_⟩
      simp only [entries, Set.mem_singleton_iff]
      refine ⟨fun e => e ▸ ⟨hS.1, h0⟩, fun ⟨ha, _⟩ => ?_⟩
      rcases Relation.ReflTransGen.cases_head (R.below hS a ha) with e | ⟨z, hz, -⟩
      · exact e.symm
      · simp [SubRel, h0] at hz
    by_cases hp : H.partitioned x = true
    · have : ∀ c, ∃ v, ∀ y ∈ H.sub x, H.comp x y = c →
          OrdMeans H (fun x => [x]) y v ∧ Matches H (S.filter (H.SubStar y)) v := fun c => by
        by_cases hc : ∃ y ∈ H.sub x, H.comp x y = c
        · obtain ⟨y, hy, rfl⟩ := hc
          obtain ⟨v, hv⟩ := ih y (.single hy) _ (R.prod_mp hp hS hy)
          exact ⟨v, fun z hz e => R.single x hp y hy z hz e.symm ▸ hv⟩
        · exact ⟨.tup [], fun y hy e => absurd ⟨y, hy, e⟩ hc⟩
      choose g hg using this
      refine ⟨_, (R.means_prod_iff hp _).2 ⟨g, rfl, fun y hy => (hg _ y hy rfl).1⟩, fun a => ?_⟩
      rw [mem_entries_tup]
      constructor
      · rintro ⟨y, hy, ha⟩
        exact ((hg _ y hy rfl).2 a).1 ha |>.imp_left fun h => (Finset.mem_filter.1 h).1
      · rintro ⟨ha, h1⟩
        rcases Relation.ReflTransGen.cases_head (R.below hS a ha) with rfl | ⟨y, hy, hya⟩
        · exact absurd h1 h0
        · exact ⟨y, hy, ((hg _ y hy rfl).2 a).2 ⟨Finset.mem_filter.2 ⟨ha, hya⟩, h1⟩⟩
    · obtain ⟨y, hy, T, hT, rfl⟩ := R.union_mp h0 (by simpa using hp) hS
      obtain ⟨v, hv, m⟩ := ih y (.single hy) T hT
      exact ⟨v, .union h0 (by simpa using hp) hy hv, (matches_insert h0).2 m⟩

theorem exists_config (x : Fin n) : ∀ v, OrdMeans H (fun x => [x]) x v →
    ∃ S, LegalAt H x S ∧ Matches H S v := by
  induction x using R.wf'.induction with
  | _ x ih =>
    intro v hv
    rcases ordMeans_cases H _ hv with ⟨h0, d, hd, rfl⟩ | ⟨h0, hp, y, hy, hv⟩ | ⟨hp, -⟩
    · obtain rfl := List.mem_singleton.1 hd
      exact ⟨{d}, by simp [LegalAt, h0, H.partitioned_false_of_sub_nil h0],
        fun a => by simpa [entries] using fun e : a = d => e ▸ h0⟩
    · obtain ⟨T, hT, m⟩ := ih y (.single hy) v hv
      exact ⟨_, R.union_mpr hp hy hT, (matches_insert h0).2 m⟩
    · obtain ⟨g, rfl, hg⟩ := (R.means_prod_iff hp v).1 hv
      have : ∀ y, ∃ T, y ∈ H.sub x → LegalAt H y T ∧ Matches H T (g (H.comp x y)) := fun y => by
        by_cases hy : y ∈ H.sub x
        · exact (ih y (.single hy) _ (hg y hy)).imp fun _ h _ => h
        · exact ⟨∅, fun h => absurd h hy⟩
      choose f hf using this
      have h0 : H.sub x ≠ [] := fun e => by simp [H.partitioned_false_of_sub_nil e] at hp
      refine ⟨_, R.prod_mpr hp fun y hy => (hf y hy).1, (matches_insert h0).2 fun a => ?_⟩
      rw [mem_entries_tup]
      simp only [Finset.mem_biUnion, List.mem_toFinset]
      exact ⟨fun ⟨y, hy, ha⟩ => (((hf y hy).2 a).1 ha).imp_left fun h => ⟨y, hy, h⟩,
        fun ⟨⟨y, hy, ha⟩, h1⟩ => ⟨y, hy, ((hf y hy).2 a).2 ⟨ha, h1⟩⟩⟩

theorem star_of_entry {x a : Fin n} {v : Value (Fin n)} (hv : OrdMeans H (fun x => [x]) x v)
    (ha : a ∈ entries v) : H.SubStar x a :=
  have ⟨_, hS, m⟩ := R.exists_config x v hv
  R.below hS a ((m a).1 ha).1

end Regular

/-- No two immediate subnodes of an unpartitioned node below `r` have values with the same entries. -/
def Separated (H : FinHigraph n) (r : Fin n) : Prop :=
  ∀ x, H.SubStar r x → H.partitioned x = false → ∀ y ∈ H.sub x, ∀ z ∈ H.sub x, y ≠ z →
    ∀ v w, OrdMeans H (fun x => [x]) y v → OrdMeans H (fun x => [x]) z w → entries v ≠ entries w

namespace Regular

variable (R : Regular H)
include R

theorem value_ext (x : Fin n) (hs : Separated H x) : ∀ v w, OrdMeans H (fun x => [x]) x v →
    OrdMeans H (fun x => [x]) x w → entries v = entries w → v = w := by
  induction x using R.wf'.induction with
  | _ x ih =>
    intro v w hv hw e
    have ih' := fun y (hy : y ∈ H.sub x) => ih y (.single hy) fun u hu => hs u (.head hy hu)
    rcases ordMeans_cases H _ hv with ⟨h0, d, hd, rfl⟩ | ⟨h0, hp, y, hy, hv⟩ | ⟨hp, -⟩
    · rcases ordMeans_cases H _ hw with ⟨-, d', hd', rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · rw [List.mem_singleton.1 hd, List.mem_singleton.1 hd']
      · exact absurd h0 h
      · simp [H.partitioned_false_of_sub_nil h0] at h
    · rcases ordMeans_cases H _ hw with ⟨h, -⟩ | ⟨-, -, z, hz, hw⟩ | ⟨h, -⟩
      · exact absurd h h0
      · by_cases hyz : y = z
        · subst hyz; exact ih' y hy v w hv hw e
        · exact absurd e (hs x .refl hp y hy z hz hyz v w hv hw)
      · simp [hp] at h
    · obtain ⟨g, rfl, hg⟩ := (R.means_prod_iff hp v).1 hv
      obtain ⟨g', rfl, hg'⟩ := (R.means_prod_iff hp w).1 hw
      refine congrArg _ (List.map_congr_left fun c hc => ?_)
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hc)
      have key : ∀ g g' : ℕ → Value (Fin n), (∀ y ∈ H.sub x, OrdMeans H (fun x => [x]) y (g (H.comp x y))) →
          (∀ y ∈ H.sub x, OrdMeans H (fun x => [x]) y (g' (H.comp x y))) →
          entries (.tup ((H.labels x).map g)) = entries (.tup ((H.labels x).map g')) →
          entries (g (H.comp x y)) ⊆ entries (g' (H.comp x y)) := by
        intro g g' hg hg' e a ha
        obtain ⟨z, hz, k⟩ := (mem_entries_tup g').1 (e ▸ (mem_entries_tup g).2 ⟨y, hy, ha⟩)
        exact R.apart hp hy hz (R.star_of_entry (hg y hy) ha) (R.star_of_entry (hg' z hz) k) ▸ k
      exact ih' y hy _ _ (hg y hy) (hg' y hy) ((key g g' hg hg' e).antisymm (key g' g hg' hg e.symm))

theorem config_ext (x : Fin n) (hs : Separated H x) : ∀ S T, LegalAt H x S → LegalAt H x T →
    (∀ a, H.sub a = [] → (a ∈ S ↔ a ∈ T)) → S = T := by
  classical
  induction x using R.wf'.induction with
  | _ x ih =>
    intro S T hS hT e
    have ih' := fun y (hy : y ∈ H.sub x) => ih y (.single hy) fun u hu => hs u (.head hy hu)
    by_cases h0 : H.sub x = []
    · have : ∀ S, LegalAt H x S → S = {x} := fun S hS => Finset.eq_singleton_iff_unique_mem.2 ⟨hS.1, fun a ha => by
        rcases Relation.ReflTransGen.cases_head (R.below hS a ha) with e | ⟨z, hz, -⟩
        · exact e.symm
        · simp [SubRel, h0] at hz⟩
      rw [this S hS, this T hT]
    by_cases hp : H.partitioned x = true
    · have key : ∀ S T, LegalAt H x S → LegalAt H x T → (∀ a, H.sub a = [] → (a ∈ S ↔ a ∈ T)) → S ⊆ T := by
        intro S T hS hT e u hu
        rcases Relation.ReflTransGen.cases_head (R.below hS u hu) with rfl | ⟨y, hy, hyu⟩
        · exact hT.1
        · have := ih' y hy _ _ (R.prod_mp hp hS hy) (R.prod_mp hp hT hy) fun a ha => by simp [e a ha]
          exact (Finset.mem_filter.1 (this ▸ Finset.mem_filter.2 ⟨hu, hyu⟩)).1
      exact (key S T hS hT e).antisymm (key T S hT hS fun a ha => (e a ha).symm)
    · have hp : H.partitioned x = false := by simpa using hp
      obtain ⟨y, hy, S, hS', rfl⟩ := R.union_mp h0 hp hS
      obtain ⟨z, hz, T, hT', rfl⟩ := R.union_mp h0 hp hT
      clear hS hT
      have e : ∀ a, H.sub a = [] → (a ∈ S ↔ a ∈ T) := fun a ha => by
        have : a ≠ x := fun e => h0 (e ▸ ha)
        simpa [this] using e a ha
      by_cases hyz : y = z
      · subst hyz; rw [ih' y hy S T hS' hT' e]
      · obtain ⟨v, hv, m⟩ := R.exists_value y S hS'
        obtain ⟨w, hw, m'⟩ := R.exists_value z T hT'
        refine absurd (Set.ext fun a => ?_) (hs x .refl hp y hy z hz hyz v w hv hw)
        rw [m a, m' a]; exact and_congr_left (e a)

theorem collision_up {r x : Fin n} (h : H.SubStar r x)
    (hx : ∃ S T, LegalAt H x S ∧ LegalAt H x T ∧ S ≠ T ∧ ∀ a, H.sub a = [] → (a ∈ S ↔ a ∈ T)) :
    ∃ S T, LegalAt H r S ∧ LegalAt H r T ∧ S ≠ T ∧ ∀ a, H.sub a = [] → (a ∈ S ↔ a ∈ T) := by
  classical
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hx
  | @head p y hy _ ih =>
    obtain ⟨S, T, hS, hT, hne, e⟩ := ih
    by_cases hp : H.partitioned p = true
    · choose f hf using R.exists_legal
      have leg : ∀ U, LegalAt H y U → ∀ z ∈ H.sub p, LegalAt H z (Function.update f y U z) := by
        intro U hU z _
        by_cases hz : z = y
        · subst hz; simpa using hU
        · simpa [hz] using hf z
      refine ⟨_, _, R.prod_mpr hp (leg S hS), R.prod_mpr hp (leg T hT), fun h => hne ?_, fun a ha => ?_⟩
      · have key : ∀ U, LegalAt H y U → U = (insert p ((H.sub p).toFinset.biUnion (Function.update f y U))).filter
            (H.SubStar y) := by
          intro U hU; ext u
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_biUnion, List.mem_toFinset]
          refine ⟨fun hu => ⟨.inr ⟨y, hy, by simpa using hu⟩, R.below hU u hu⟩, ?_⟩
          rintro ⟨rfl | ⟨z, hz, hu⟩, hyu⟩
          · exact absurd hyu (R.not_star hy)
          · obtain rfl := R.apart hp hy hz hyu (R.below (leg U hU z hz) u hu)
            simpa using hu
        rw [key S hS, h, ← key T hT]
      · simp only [Finset.mem_insert, Finset.mem_biUnion, List.mem_toFinset]
        refine or_congr Iff.rfl (exists_congr fun z => and_congr_right fun _ => ?_)
        by_cases hz : z = y
        · subst hz; simpa using e a ha
        · simp [hz]
    · have hp : H.partitioned p = false := by simpa using hp
      refine ⟨_, _, R.union_mpr hp hy hS, R.union_mpr hp hy hT, fun h => hne ?_, fun a ha => by simp [e a ha]⟩
      rw [← Finset.erase_insert (R.notMem hy hS), h, Finset.erase_insert (R.notMem hy hT)]

theorem separated_of_unique {r : Fin n} (h : ∀ v, OrdMeans H (fun x => [x]) r v →
    ∃! S, LegalAt H r S ∧ Matches H S v) : Separated H r := by
  intro x hx hp y hy z hz hyz v w hv hw e
  obtain ⟨S, hS, m⟩ := R.exists_config y v hv
  obtain ⟨T, hT, m'⟩ := R.exists_config z w hw
  have e' : ∀ a, H.sub a = [] → (a ∈ S ↔ a ∈ T) := fun a ha => by
    simpa [ha] using (m a).symm.trans ((Set.ext_iff.1 e a).trans (m' a))
  have hne : insert x S ≠ insert x T := fun h => by
    rcases Finset.mem_insert.1 (h ▸ Finset.mem_insert_of_mem hS.1 : y ∈ insert x T) with e | hyT
    · exact R.not_star hy (e ▸ .refl)
    · exact hyz (R.immediate x z hz y hy (R.below hT y hyT)).symm
  obtain ⟨S, T, hS, hT, hne, e⟩ := R.collision_up hx
    ⟨_, _, R.union_mpr hp hy hS, R.union_mpr hp hz hT, hne, fun a ha => by simp [e' a ha]⟩
  obtain ⟨u, hu, mu⟩ := R.exists_value r S hS
  exact hne ((h u hu).unique ⟨hS, mu⟩ ⟨hT, fun a => (mu a).trans (and_congr_left (e a))⟩)

theorem faithful_iff (r : Fin n) : Faithful H r ↔ Separated H r := by
  constructor
  · exact fun h => R.separated_of_unique h.2
  · refine fun hs => ⟨fun S hS => ?_, fun v hv => ?_⟩
    · obtain ⟨v, hv, m⟩ := R.exists_value r S hS
      exact ⟨v, ⟨hv, m⟩, fun w ⟨hw, m'⟩ => R.value_ext r hs w v hw hv
        (Set.ext fun a => (m' a).trans (m a).symm)⟩
    · obtain ⟨S, hS, m⟩ := R.exists_config r v hv
      refine ⟨S, ⟨hS, m⟩, fun T ⟨hT, m'⟩ => R.config_ext r hs T S hT hS fun a ha => ?_⟩
      simpa [ha] using (m' a).symm.trans (m a)

theorem flattened_iff (r : Fin n) :
    ((∀ S, LegalAt H r S → ∃! u, u ∈ toSVal '' {v | OrdMeans H (fun x => [x]) r v} ∧
        ∀ a, a ∈ u.entries ↔ a ∈ S ∧ H.sub a = []) ∧
      ∀ u ∈ toSVal '' {v | OrdMeans H (fun x => [x]) r v},
        ∃! S, LegalAt H r S ∧ ∀ a, a ∈ u.entries ↔ a ∈ S ∧ H.sub a = []) ↔ Separated H r := by
  constructor
  · refine fun h => R.separated_of_unique fun v hv => ?_
    simpa only [Matches, sval_entries_toSVal] using h.2 _ ⟨v, hv, rfl⟩
  · intro hs
    have h := (R.faithful_iff r).2 hs
    refine ⟨fun S hS => ?_, ?_⟩
    · obtain ⟨v, ⟨hv, m⟩, k⟩ := h.1 S hS
      refine ⟨toSVal v, ⟨⟨v, hv, rfl⟩, by rwa [sval_entries_toSVal]⟩, ?_⟩
      rintro _ ⟨⟨w, hw, rfl⟩, m'⟩
      rw [sval_entries_toSVal] at m'
      rw [k w ⟨hw, m'⟩]
    · rintro _ ⟨v, hv, rfl⟩
      simpa only [Matches, sval_entries_toSVal] using h.2 v hv

end Regular

theorem faithful_of_unshared (hA : H.Acyclic) (tree : ∀ x x' y, y ∈ H.sub x → y ∈ H.sub x' → x = x')
    (single : ∀ x, H.partitioned x = true → ∀ y ∈ H.sub x, ∀ z ∈ H.sub x, H.comp x y = H.comp x z → y = z)
    (r : Fin n) : Faithful H r := by
  have imm : ∀ x, ∀ y ∈ H.sub x, ∀ z ∈ H.sub x, H.SubStar y z → y = z := fun x y hy z hz h => by
    rcases Relation.ReflTransGen.cases_tail h with e | ⟨p, hyp, hpz⟩
    · exact e.symm
    · obtain rfl := tree _ _ _ hz hpz
      exact absurd (Relation.TransGen.head' hy hyp) (hA _)
  have apart : ∀ x, ∀ y ∈ H.sub x, ∀ z ∈ H.sub x, ∀ a, H.SubStar y a → H.SubStar z a → y = z := by
    intro x y hy z hz a ha hb
    have := Relation.ReflTransGen.total_of_right_unique (r := flip H.SubRel) (fun a b c h k => tree _ _ _ h k)
      (Relation.reflTransGen_swap.2 ha) (Relation.reflTransGen_swap.2 hb)
    exact this.elim (fun h => (imm x z hz y hy (Relation.reflTransGen_swap.1 h)).symm)
      fun h => imm x y hy z hz (Relation.reflTransGen_swap.1 h)
  have hc := H.check_of_acyclic hA
  have R : Regular H := ⟨hA, single, by
    simp only [disjointStar, decide_eq_true_eq]
    exact fun x y hy z hz hne a ha hb => hne (congrArg _ (apart x y hy z hz a
      ((H.subStar_iff_mem_desc hc _ _).2 ha) ((H.subStar_iff_mem_desc hc _ _).2 hb))), imm⟩
  refine (R.faithful_iff r).2 fun x _ _ y hy z hz hyz v w hv hw e => ?_
  obtain ⟨a, ha⟩ := entries_nonempty hv
  exact hyz (apart x y hy z hz a (R.star_of_entry hv ha) (R.star_of_entry hw (e ▸ ha)))

theorem faithful_not_regular :
    let H := FinHigraph.mk' 3 [[1, 2], [2]] [] []
    Faithful H 0 ∧ ¬ Regular H := by
  intro H
  have hv : ∀ v, OrdMeans H (fun x => [x]) 0 v ↔ v = .atom 2 := fun v => by
    rw [← mem_ordMeaning H _ (by decide +kernel), show ordMeaning H (fun x => [x]) 0 = [.atom 2, .atom 2] by
      decide +kernel]
    simp
  have hS : ∀ S, LegalAt H 0 S ↔ S = {0, 2} := by decide +kernel
  have hm : Matches H {0, 2} (.atom 2) := by
    have : ∀ a : Fin 3, a = 2 ↔ a ∈ ({0, 2} : Finset (Fin 3)) ∧ H.sub a = [] := by decide +kernel
    exact this
  refine ⟨⟨fun S h => ?_, fun v h => ?_⟩, fun R => ?_⟩
  · obtain rfl := (hS S).1 h
    exact ⟨_, ⟨(hv _).2 rfl, hm⟩, fun w h => (hv w).1 h.1⟩
  · obtain rfl := (hv v).1 h
    exact ⟨_, ⟨(hS _).2 rfl, hm⟩, fun T h => (hS T).1 h.1⟩
  · exact absurd (R.immediate 0 1 (by decide +kernel) 2 (by decide +kernel) (.single (by
      show (2 : Fin 3) ∈ H.sub 1; decide +kernel))) (by decide)

/-! ## Limits

Presentations in which the correspondence fails, with the tag values and the legal configurations listed in full.

* `shared_alternatives`: two alternatives share a subnode, and two configurations have one value.
* `shared_components`: two orthogonal nodes share a subnode, and two of the four values have no configuration.
* `crowded_component`: one orthogonal component has two subnodes; the configuration holds both, and no value does.
* `alternative_below`: one alternative lies below another, partitioned one, and a value has no configuration. -/

namespace Limits

theorem shared_alternatives :
    let H := FinHigraph.mk' 4 [[1, 2], [3], [3]] [] []
    ordMeaning H (fun x => [x]) 0 = [.atom 3, .atom 3] ∧
      Finset.univ.filter (LegalAt H 0) = {{0, 1, 3}, {0, 2, 3}} := by decide +kernel

theorem shared_components :
    let H := FinHigraph.mk' 6 [[1, 2], [3, 4], [3, 5]] [[0, 0, 1]] []
    ordMeaning H (fun x => [x]) 0 = [.tup [.atom 3, .atom 3], .tup [.atom 4, .atom 3], .tup [.atom 3, .atom 5],
        .tup [.atom 4, .atom 5]] ∧
      Finset.univ.filter (LegalAt H 0) = {{0, 1, 2, 3}, {0, 1, 2, 4, 5}} := by decide +kernel

theorem crowded_component :
    let H := FinHigraph.mk' 4 [[1, 2, 3]] [[0, 0, 0, 1]] []
    ordMeaning H (fun x => [x]) 0 = [.tup [.atom 1, .atom 3], .tup [.atom 2, .atom 3]] ∧
      Finset.univ.filter (LegalAt H 0) = {{0, 1, 2, 3}} := by decide +kernel

theorem alternative_below :
    let H := FinHigraph.mk' 4 [[1, 2], [2, 3]] [[], [0, 0, 0, 1]] []
    ordMeaning H (fun x => [x]) 0 = [.tup [.atom 2, .atom 3], .atom 2] ∧
      Finset.univ.filter (LegalAt H 0) = {{0, 2}} := by decide +kernel

end Limits

end Cascade.Correspondence.Harel.LegalConfigurations
