import Research.A002.NestedProduct

/-!
# A002 — the optional-component product, a rival to Harel's product

A configuration on a vent may have a water heater alone, or a water heater and a furnace:
removing an aspect yields a *different* configuration, not an empty one.  The rival reading
(`Opt`): tuples with one entry per component, each entry either *present* (a value of that
component's meaning) or *absent* (`none`).  **Choice made here:** the all-absent tuple is excluded
(`Opt`); the variant that keeps it is `Opt0`.

* `hprod_nonempty_iff` (Harel: annihilation with converse) vs `opt_nonempty_iff` (rival: nonempty
  iff *some* component is nonempty) and `opt0_allAbsent` (the variant is never empty).
* `hprod_embed`, `opt_total_iff`: Harel's product embeds (by `some`) as exactly the total tuples.
  With mandatory flags (`OptR`): `optR_all_mandatory` (all mandatory ⇒ equal to Harel's product)
  and `optR_eq_hprod_iff` (with ≥ 2 nonempty components: equal iff all mandatory).
* On any finite presentation: `OptMeans`, `optMeans_nonempty_iff`, `ordMeans_nonempty_iff`,
  `ordMeans_embed`, `optMeans_participation`, `optMeans_present_constituent`.
* Encoding in Harel's product by an *absent marker* per component: `enc_iff` (the encoded product
  is exactly the decoded `Opt0`, all-absent tuple included), `dec_injective` (faithful iff the
  marker is fresh), `dec_collision`, and `enc_not_rectangular` (the rival `Opt`, without the
  all-absent tuple, is not a Harel product of any components).
-/

namespace A002.Optional
open Cascade Cascade.FinHigraph

section Abstract
variable {α : Type}

/-- Harel's (label-ordered) product of component meanings. -/
def HProd (Ms : List (α → Prop)) (vs : List α) : Prop := List.Forall₂ (fun M v => M v) Ms vs

/-- Entry relation of the optional product: absent, or present in the component's meaning. -/
def OptEntry (M : α → Prop) (o : Option α) : Prop := ∀ w, o = some w → M w

/-- Optional product, all-absent tuple included. -/
def Opt0 (Ms : List (α → Prop)) (os : List (Option α)) : Prop := List.Forall₂ OptEntry Ms os

/-- **Optional-component product** (chosen reading): all-absent tuple excluded. -/
def Opt (Ms : List (α → Prop)) (os : List (Option α)) : Prop := Opt0 Ms os ∧ ∃ w, some w ∈ os

theorem forall₂_mem_right {β γ : Type} {R : β → γ → Prop} :
    ∀ {l : List β} {u : List γ}, List.Forall₂ R l u → ∀ o ∈ u, ∃ M ∈ l, R M o
  | [], [], _, o, ho => by simp at ho
  | _ :: _, _ :: _, .cons h1 h2, o, ho => by
    rcases List.mem_cons.1 ho with rfl | ho
    · exact ⟨_, List.mem_cons_self, h1⟩
    · obtain ⟨M, hM, h⟩ := forall₂_mem_right h2 o ho
      exact ⟨M, List.mem_cons_of_mem _ hM, h⟩

/-- **Harel: annihilation with converse** — the product is nonempty iff every component is. -/
theorem hprod_nonempty_iff : ∀ Ms : List (α → Prop), (∃ vs, HProd Ms vs) ↔ ∀ M ∈ Ms, ∃ w, M w
  | [] => ⟨fun _ M hM => by simp at hM, fun _ => ⟨[], .nil⟩⟩
  | M :: Ms => by
    constructor
    · rintro ⟨vs, h⟩
      cases h with
      | cons h1 h2 =>
        intro M' hM'
        rcases List.mem_cons.1 hM' with rfl | hM'
        · exact ⟨_, h1⟩
        · exact (hprod_nonempty_iff Ms).1 ⟨_, h2⟩ M' hM'
    · intro h
      obtain ⟨w, hw⟩ := h M List.mem_cons_self
      obtain ⟨vs, hvs⟩ := (hprod_nonempty_iff Ms).2 (fun M' hM' => h M' (List.mem_cons_of_mem _ hM'))
      exact ⟨w :: vs, .cons hw hvs⟩

theorem opt0_allAbsent : ∀ Ms : List (α → Prop), Opt0 Ms (Ms.map fun _ => none)
  | [] => .nil
  | _ :: Ms => .cons (fun _ e => by cases e) (opt0_allAbsent Ms)

/-- The variant keeping the all-absent tuple is never empty. -/
theorem opt0_nonempty (Ms : List (α → Prop)) : ∃ os, Opt0 Ms os := ⟨_, opt0_allAbsent Ms⟩

theorem opt0_single {w : α} {M : α → Prop} (hw : M w) :
    ∀ Ms : List (α → Prop), M ∈ Ms → ∃ os, Opt0 Ms os ∧ some w ∈ os
  | [], h => by simp at h
  | M' :: Ms, h => by
    by_cases e : M' = M
    · subst e
      exact ⟨some w :: Ms.map (fun _ => none),
        .cons (fun w' e => by cases e; exact hw) (opt0_allAbsent Ms), List.mem_cons_self⟩
    · have hM : M ∈ Ms := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm e
        · exact h
      obtain ⟨os, h1, h2⟩ := opt0_single hw Ms hM
      exact ⟨none :: os, .cons (fun _ e => by cases e) h1, List.mem_cons_of_mem _ h2⟩

/-- **No annihilation**: the optional product is nonempty iff *some* component is nonempty. -/
theorem opt_nonempty_iff (Ms : List (α → Prop)) : (∃ os, Opt Ms os) ↔ ∃ M ∈ Ms, ∃ w, M w := by
  constructor
  · rintro ⟨os, h0, w, hw⟩
    obtain ⟨M, hM, h⟩ := forall₂_mem_right h0 _ hw
    exact ⟨M, hM, w, h w rfl⟩
  · rintro ⟨M, hM, w, hw⟩
    obtain ⟨os, h1, h2⟩ := opt0_single hw Ms hM
    exact ⟨os, h1, w, h2⟩

/-- Harel's product embeds (entrywise `some`). -/
theorem hprod_embed {Ms : List (α → Prop)} {vs : List α} (h : HProd Ms vs) :
    Opt0 Ms (vs.map some) := by
  unfold HProd at h
  induction h with
  | nil => exact .nil
  | cons h1 _ ih => exact .cons (fun w e => by cases e; exact h1) ih

theorem hprod_embed_opt {Ms : List (α → Prop)} {vs : List α} (h : HProd Ms vs) (hne : Ms ≠ []) :
    Opt Ms (vs.map some) := by
  refine ⟨hprod_embed h, ?_⟩
  cases h with
  | nil => exact absurd rfl hne
  | cons _ _ => exact ⟨_, List.mem_cons_self⟩

/-- The embedding is injective. -/
theorem embed_injective : Function.Injective (fun vs : List α => vs.map some) :=
  List.map_injective_iff.2 (Option.some_injective α)

/-- **The image of the embedding is the total tuples.** -/
theorem opt0_total_iff (Ms : List (α → Prop)) (os : List (Option α)) :
    (Opt0 Ms os ∧ ∀ o ∈ os, o.isSome = true) ↔ ∃ vs, os = vs.map some ∧ HProd Ms vs := by
  constructor
  · rintro ⟨h0, ht⟩
    unfold Opt0 at h0
    induction h0 with
    | nil => exact ⟨[], rfl, .nil⟩
    | @cons M o Ms os h1 _ ih =>
      obtain ⟨vs, rfl, hvs⟩ := ih (fun o' ho' => ht o' (List.mem_cons_of_mem _ ho'))
      obtain ⟨w, rfl⟩ := Option.isSome_iff_exists.1 (ht o List.mem_cons_self)
      exact ⟨w :: vs, rfl, .cons (h1 w rfl) hvs⟩
  · rintro ⟨vs, rfl, h⟩
    exact ⟨hprod_embed h, by simp⟩

theorem opt_total_iff {Ms : List (α → Prop)} (hne : Ms ≠ []) (os : List (Option α)) :
    (Opt Ms os ∧ ∀ o ∈ os, o.isSome = true) ↔ ∃ vs, os = vs.map some ∧ HProd Ms vs := by
  rw [← opt0_total_iff]
  constructor
  · rintro ⟨⟨h0, -⟩, ht⟩; exact ⟨h0, ht⟩
  · rintro ⟨h0, ht⟩
    refine ⟨⟨h0, ?_⟩, ht⟩
    cases h0 with
    | nil => exact absurd rfl hne
    | @cons _ o _ _ _ _ =>
      obtain ⟨w, rfl⟩ := Option.isSome_iff_exists.1 (ht o List.mem_cons_self)
      exact ⟨w, List.mem_cons_self⟩

/-! ### Mandatory and optional components -/

/-- Entry relation with a mandatory flag: a mandatory entry must be present. -/
abbrev ReqEntry (C : (α → Prop) × Bool) (o : Option α) : Prop :=
  (C.2 = true → o.isSome = true) ∧ ∀ w, o = some w → C.1 w

/-- Optional product with mandatory flags, all-absent tuple excluded. -/
def OptR (Cs : List ((α → Prop) × Bool)) (os : List (Option α)) : Prop :=
  List.Forall₂ ReqEntry Cs os ∧ ∃ w, some w ∈ os

/-- **All components mandatory: the rival is Harel's product** (through the embedding). -/
theorem optR_all_mandatory {Cs : List ((α → Prop) × Bool)} (hm : ∀ C ∈ Cs, C.2 = true)
    (hne : Cs ≠ []) (os : List (Option α)) :
    OptR Cs os ↔ ∃ vs, os = vs.map some ∧ HProd (Cs.map Prod.fst) vs := by
  have key : List.Forall₂ ReqEntry Cs os ↔ ∃ vs, os = vs.map some ∧ HProd (Cs.map Prod.fst) vs := by
    unfold HProd; simp only [List.forall₂_map_left_iff]
    constructor
    · intro h
      clear hne
      induction h with
      | nil => exact ⟨[], rfl, .nil⟩
      | @cons C o Cs os h1 _ ih =>
        obtain ⟨vs, rfl, hvs⟩ := ih (fun C' hC' => hm C' (List.mem_cons_of_mem _ hC'))
        obtain ⟨w, rfl⟩ := Option.isSome_iff_exists.1 (h1.1 (hm C List.mem_cons_self))
        exact ⟨w :: vs, rfl, .cons (h1.2 w rfl) hvs⟩
    · rintro ⟨vs, rfl, h⟩
      clear hm hne
      induction h with
      | nil => exact .nil
      | cons h1 _ ih => exact .cons ⟨fun _ => rfl, fun w e => by cases e; exact h1⟩ ih
  unfold OptR
  rw [key]
  constructor
  · rintro ⟨h, -⟩; exact h
  · rintro ⟨vs, rfl, h⟩
    refine ⟨⟨vs, rfl, h⟩, ?_⟩
    cases vs with
    | nil => have := h.length_eq; simp at this; exact absurd this hne
    | cons v vs' => exact ⟨v, by simp⟩

/-- A tuple with one absent entry at an optional component and all others present. -/
theorem exists_one_absent : ∀ Cs : List ((α → Prop) × Bool), (∀ C ∈ Cs, ∃ w, C.1 w) →
    (∃ C ∈ Cs, C.2 = false) →
    ∃ vs1 vs2 : List α, List.Forall₂ ReqEntry Cs (vs1.map some ++ none :: vs2.map some) ∧
      vs1.length + vs2.length + 1 = Cs.length
  | [], _, ⟨C, hC, _⟩ => by simp at hC
  | C :: Cs, hne, hopt => by
    have hne' : ∀ C' ∈ Cs, ∃ w, C'.1 w := fun C' h => hne C' (List.mem_cons_of_mem _ h)
    cases hC : C.2
    · obtain ⟨vs, hvs⟩ := (hprod_nonempty_iff (Cs.map Prod.fst)).2 (by
        intro M hM; obtain ⟨C', hC', rfl⟩ := List.mem_map.1 hM; exact hne' C' hC')
      refine ⟨[], vs, ?_, ?_⟩
      · show List.Forall₂ ReqEntry (C :: Cs) (none :: vs.map some)
        refine .cons (show ReqEntry C none from
          ⟨fun h => (by rw [hC] at h; cases h), fun _ e => by cases e⟩) ?_
        have h' := hvs; unfold HProd at h'; rw [List.forall₂_map_left_iff] at h'
        clear hvs hopt hne hne' hC
        induction h' with
        | nil => exact .nil
        | cons h1 _ ih => exact .cons ⟨fun _ => rfl, fun w e => by cases e; exact h1⟩ ih
      · have := hvs.length_eq; simp at this ⊢; omega
    · obtain ⟨w, hw⟩ := hne C List.mem_cons_self
      have hopt' : ∃ C' ∈ Cs, C'.2 = false := by
        obtain ⟨C', hC', h⟩ := hopt
        rcases List.mem_cons.1 hC' with rfl | hC'
        · rw [hC] at h; cases h
        · exact ⟨C', hC', h⟩
      obtain ⟨vs1, vs2, h, hl⟩ := exists_one_absent Cs hne' hopt'
      refine ⟨w :: vs1, vs2, .cons ⟨fun _ => rfl, fun w' e => by cases e; exact hw⟩ h, ?_⟩
      simp; omega

/-- **Equality iff every component is mandatory** (for at least two components, each nonempty).
Both hypotheses are needed: with all components empty, or with one component, an optional flag
changes nothing (`optR_single_optional`). -/
theorem optR_eq_hprod_iff {Cs : List ((α → Prop) × Bool)} (hne : ∀ C ∈ Cs, ∃ w, C.1 w)
    (h2 : 2 ≤ Cs.length) :
    (∀ os, OptR Cs os ↔ ∃ vs, os = vs.map some ∧ HProd (Cs.map Prod.fst) vs) ↔
      ∀ C ∈ Cs, C.2 = true := by
  constructor
  · intro h
    by_contra hall
    have hopt : ∃ C ∈ Cs, C.2 = false := by
      by_contra hno
      exact hall fun C hC => by
        cases e : C.2
        · exact absurd ⟨C, hC, e⟩ hno
        · rfl
    obtain ⟨vs1, vs2, hf, hl⟩ := exists_one_absent Cs hne hopt
    have hpres : ∃ w, some w ∈ vs1.map some ++ none :: vs2.map some := by
      rcases vs1 with _ | ⟨w, _⟩
      · rcases vs2 with _ | ⟨w, _⟩
        · simp at hl; omega
        · exact ⟨w, by simp⟩
      · exact ⟨w, by simp⟩
    obtain ⟨vs, e, -⟩ := (h _).1 ⟨hf, hpres⟩
    have : none ∈ vs.map some := e ▸ (by simp)
    simp at this
  · intro hm os
    exact optR_all_mandatory hm (by rintro rfl; simp at h2) os

/-- With a single component, an optional flag changes nothing (the all-absent tuple is excluded). -/
theorem optR_single_optional (M : α → Prop) (os : List (Option α)) :
    OptR [(M, false)] os ↔ ∃ vs, os = vs.map some ∧ HProd [M] vs := by
  constructor
  · rintro ⟨h, w, hw⟩
    cases h with
    | cons h1 h2 =>
      cases h2
      simp at hw; subst hw
      exact ⟨[w], rfl, .cons (h1.2 w rfl) .nil⟩
  · rintro ⟨vs, rfl, h⟩
    cases h with
    | @cons _ b _ _ h1 h2 =>
      cases h2
      exact ⟨show List.Forall₂ ReqEntry [(M, false)] [some b] from
        .cons ⟨fun h => (by cases h), fun w e => by cases e; exact h1⟩ .nil, b, by simp⟩

/-! ### Encoding the rival in Harel's product with an absent marker per component -/

/-- Each component gains its marker `a` as an extra member. -/
def enc (Ms : List (α → Prop)) (as : List α) : List (α → Prop) :=
  List.zipWith (fun M a v => M v ∨ v = a) Ms as

/-- Decoding: an absent entry becomes the component's marker. -/
def dec (os : List (Option α)) (as : List α) : List α := List.zipWith (fun o a => o.getD a) os as

/-- **The encoded Harel product is exactly the decoded optional product with the all-absent tuple
included.** -/
theorem enc_iff : ∀ (Ms : List (α → Prop)) (as : List α), Ms.length = as.length →
    ∀ vs, HProd (enc Ms as) vs ↔ ∃ os, Opt0 Ms os ∧ vs = dec os as
  | [], [], _, vs => by
    constructor
    · intro h; cases h; exact ⟨[], .nil, rfl⟩
    · rintro ⟨os, h, rfl⟩; cases h; exact .nil
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | M :: Ms, a :: as, hl, vs => by
    have hl' : Ms.length = as.length := by simpa using hl
    constructor
    · intro h
      cases h with
      | @cons _ v _ vs' h1 h2 =>
        obtain ⟨os, hos, rfl⟩ := (enc_iff Ms as hl' vs').1 h2
        rcases h1 with h1 | rfl
        · exact ⟨some v :: os, .cons (fun w e => by cases e; exact h1) hos, rfl⟩
        · exact ⟨none :: os, .cons (fun _ e => by cases e) hos, rfl⟩
    · rintro ⟨os, h, rfl⟩
      cases h with
      | @cons _ o _ os' h1 h2 =>
        refine .cons ?_ ((enc_iff Ms as hl' _).2 ⟨os', h2, rfl⟩)
        cases o with
        | none => exact Or.inr rfl
        | some w => exact Or.inl (h1 w rfl)

/-- The all-absent tuple is always in the encoded product: it decodes to the markers themselves. -/
theorem enc_allAbsent (Ms : List (α → Prop)) (as : List α) (hl : Ms.length = as.length) :
    HProd (enc Ms as) as := by
  suffices hd : ∀ (Ms : List (α → Prop)) (as : List α), Ms.length = as.length →
      dec (Ms.map fun _ => none) as = as from
    (enc_iff Ms as hl as).2 ⟨_, opt0_allAbsent Ms, (hd Ms as hl).symm⟩
  intro Ms as hl
  induction as generalizing Ms with
  | nil => cases Ms <;> rfl
  | cons a as ih =>
    cases Ms with
    | nil => simp at hl
    | cons M Ms =>
      simp only [List.map_cons, dec, List.zipWith_cons_cons, Option.getD_none]
      exact congrArg _ (ih Ms (by simpa using hl))

/-- **Faithfulness**: if each marker is fresh (not in its component's meaning), decoding is
injective on the optional product, so the encoded product is in bijection with `Opt0`. -/
theorem dec_injective : ∀ {Ms : List (α → Prop)} {as : List α},
    List.Forall₂ (fun M a => ¬ M a) Ms as → ∀ {os os' : List (Option α)},
      Opt0 Ms os → Opt0 Ms os' → dec os as = dec os' as → os = os'
  | [], [], .nil, _, _, h, h', _ => by cases h; cases h'; rfl
  | _ :: _, _ :: _, .cons hf hfs, _, _, .cons h1 h2, .cons h1' h2', e => by
    rename_i M Ms a as o os o' os'
    simp only [dec, List.zipWith_cons_cons, List.cons.injEq] at e
    obtain ⟨e1, e2⟩ := e
    have ht := dec_injective hfs h2 h2' e2
    subst ht
    congr 1
    cases o with
    | none =>
      cases o' with
      | none => rfl
      | some w' => simp at e1; subst e1; exact absurd (h1' a rfl) hf
    | some w =>
      cases o' with
      | none => simp at e1; subst e1; exact absurd (h1 w rfl) hf
      | some w' => simp at e1; rw [e1]

/-- **Collision**: if a marker is a genuine member of its component, an absent entry and a present
entry decode to the same value. -/
theorem dec_collision {M : α → Prop} {a : α} (h : M a) :
    Opt0 [M] [none] ∧ Opt0 [M] [some a] ∧ dec [none] [a] = dec [some a] [a] ∧
      ([none] : List (Option α)) ≠ [some a] :=
  ⟨.cons (fun _ e => by cases e) .nil, .cons (fun w e => by cases e; exact h) .nil, rfl,
    by simp⟩

/-- **The rival without the all-absent tuple is not a Harel product.**  With two nonempty
components and fresh markers, no pair of component meanings has as its product exactly the
encodings of the optional configurations (water heater alone, furnace alone, both). -/
theorem enc_not_rectangular {M1 M2 : α → Prop} {a1 a2 w1 w2 : α} (hw1 : M1 w1) (hw2 : M2 w2)
    (hf1 : ¬ M1 a1) (hf2 : ¬ M2 a2) :
    ¬ ∃ N1 N2 : α → Prop, ∀ vs, HProd [N1, N2] vs ↔ ∃ os, Opt [M1, M2] os ∧ vs = dec os [a1, a2] := by
  rintro ⟨N1, N2, h⟩
  have p1 : HProd [N1, N2] [w1, a2] :=
    (h _).2 ⟨[some w1, none], ⟨.cons (fun w e => by cases e; exact hw1)
      (.cons (fun _ e => by cases e) .nil), w1, by simp⟩, rfl⟩
  have p2 : HProd [N1, N2] [a1, w2] :=
    (h _).2 ⟨[none, some w2], ⟨.cons (fun _ e => by cases e)
      (.cons (fun w e => by cases e; exact hw2) .nil), w2, by simp⟩, rfl⟩
  have p3 : HProd [N1, N2] [a1, a2] := by
    cases p1 with
    | cons _ q1 =>
      cases q1 with
      | cons q2 _ =>
        cases p2 with
        | cons r1 _ => exact .cons r1 (.cons q2 .nil)
  obtain ⟨os, ⟨h0, w, hw⟩, e⟩ := (h _).1 p3
  cases h0 with
  | @cons _ o1 _ os' e1 h0' =>
    cases h0' with
    | @cons _ o2 _ os'' e2 h0'' =>
      cases h0''
      simp only [dec, List.zipWith_cons_cons, List.zipWith_nil_left, List.cons.injEq, and_true] at e
      obtain ⟨d1, d2⟩ := e
      cases o1 with
      | some x => simp at d1; subst d1; exact hf1 (e1 _ rfl)
      | none =>
        cases o2 with
        | some x => simp at d2; subst d2; exact hf2 (e2 _ rfl)
        | none => simp at hw

end Abstract

/-! ### On a finite presentation -/

section Presentation
variable {n : ℕ} {D : Type} (H : FinHigraph n) (μ : Fin n → List D)

/-- The meaning-union of component `c` of `x`. -/
def compM (x : Fin n) (c : ℕ) : Value D → Prop := fun w => ∃ y ∈ H.component x c, OrdMeans H μ y w

/-- The components of `x`, in label order. -/
def comps (x : Fin n) : List (Value D → Prop) := (H.labels x).map (compM H μ x)

/-- **The optional-component meaning** of a partitioned blob. -/
def OptMeans (x : Fin n) (os : List (Option (Value D))) : Prop :=
  H.partitioned x = true ∧ Opt (comps H μ x) os

theorem ordMeans_tup_iff {x : Fin n} (hp : H.partitioned x = true) (vs : List (Value D)) :
    OrdMeans H μ x (.tup vs) ↔ HProd (comps H μ x) vs := by
  rw [ordMeans_partitioned_iff H μ hp]
  unfold HProd comps; rw [List.forall₂_map_left_iff]
  constructor
  · rintro ⟨vs', e, h⟩; cases e; exact h
  · intro h; exact ⟨vs, rfl, h⟩

theorem comps_ne_nil {x : Fin n} (hp : H.partitioned x = true) : comps H μ x ≠ [] := by
  intro h
  unfold comps at h
  rw [List.map_eq_nil_iff] at h
  unfold FinHigraph.partitioned at hp; rw [h] at hp; simp at hp

/-- Harel's meaning of a partitioned blob: nonempty iff every component is (annihilation). -/
theorem ordMeans_nonempty_iff {x : Fin n} (hp : H.partitioned x = true) :
    (∃ v, OrdMeans H μ x v) ↔ ∀ c ∈ H.labels x, ∃ w, compM H μ x c w := by
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨vs, rfl, -⟩ := (ordMeans_partitioned_iff H μ hp v).1 hv
    have := (hprod_nonempty_iff (comps H μ x)).1 ⟨vs, (ordMeans_tup_iff H μ hp vs).1 hv⟩
    intro c hc; exact this _ (List.mem_map_of_mem hc)
  · intro h
    obtain ⟨vs, hvs⟩ := (hprod_nonempty_iff (comps H μ x)).2 (by
      intro M hM; obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hM; exact h c hc)
    exact ⟨_, (ordMeans_tup_iff H μ hp vs).2 hvs⟩

/-- **The rival meaning of a partitioned blob is nonempty iff some component is.** -/
theorem optMeans_nonempty_iff {x : Fin n} (hp : H.partitioned x = true) :
    (∃ os, OptMeans H μ x os) ↔ ∃ c ∈ H.labels x, ∃ w, compM H μ x c w := by
  unfold OptMeans
  simp only [hp, true_and]
  rw [opt_nonempty_iff]
  constructor
  · rintro ⟨M, hM, w, hw⟩; obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hM; exact ⟨c, hc, w, hw⟩
  · rintro ⟨c, hc, w, hw⟩; exact ⟨_, List.mem_map_of_mem hc, w, hw⟩

/-- **Harel's meaning embeds into the rival**, as its total tuples. -/
theorem ordMeans_embed {x : Fin n} (hp : H.partitioned x = true) {vs : List (Value D)}
    (h : OrdMeans H μ x (.tup vs)) : OptMeans H μ x (vs.map some) :=
  ⟨hp, hprod_embed_opt ((ordMeans_tup_iff H μ hp vs).1 h) (comps_ne_nil H μ hp)⟩

theorem optMeans_total_iff {x : Fin n} (hp : H.partitioned x = true) (os : List (Option (Value D))) :
    (OptMeans H μ x os ∧ ∀ o ∈ os, o.isSome = true) ↔
      ∃ vs, os = vs.map some ∧ OrdMeans H μ x (.tup vs) := by
  unfold OptMeans
  simp only [hp, true_and, ordMeans_tup_iff H μ hp]
  exact opt_total_iff (comps_ne_nil H μ hp) os

/-- **Participation in the rival needs no sibling**: every value of every component is an entry of
some member of the rival meaning (in Harel's meaning, only when every component is nonempty). -/
theorem optMeans_participation {x : Fin n} (hp : H.partitioned x = true) {c : ℕ}
    (hc : c ∈ H.labels x) {w : Value D} (hw : compM H μ x c w) :
    ∃ os, OptMeans H μ x os ∧ some w ∈ os := by
  obtain ⟨os, h1, h2⟩ := opt0_single hw (comps H μ x) (List.mem_map_of_mem hc)
  exact ⟨os, ⟨hp, h1, w, h2⟩, h2⟩

theorem constituent_of_means_atom {y : Fin n} {b : D} (h : OrdMeans H μ y (.atom b)) :
    ConstituentOf H μ y b := by
  suffices key : ∀ y (v : Value D), OrdMeans H μ y v → ∀ b, v = .atom b → ConstituentOf H μ y b from
    key _ _ h b rfl
  intro y v hv
  induction hv using OrdMeans.rec (motive_2 := fun _ _ _ _ => True) with
  | atom h1 h2 => intro b e; cases e; exact ⟨_, Relation.ReflTransGen.refl, h1, h2⟩
  | union _ _ hy _ ih =>
    intro b e; obtain ⟨a, ha, h1, h2⟩ := ih b e; exact ⟨a, Relation.ReflTransGen.head hy ha, h1, h2⟩
  | prod _ _ _ => intro b e; cases e
  | nil => trivial
  | cons _ _ _ _ _ => trivial

/-- **Membership changes, constituency does not**: a bearer present as an entry of a member of the
rival meaning is a constituent of the blob — the same σ/μ relation as for Harel's meaning. -/
theorem optMeans_present_constituent {x : Fin n} {os : List (Option (Value D))}
    (h : OptMeans H μ x os) {b : D} (hb : some (.atom b) ∈ os) : ConstituentOf H μ x b := by
  obtain ⟨M, hM, hR⟩ := forall₂_mem_right h.2.1 _ hb
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 hM
  obtain ⟨y, hy, hm⟩ := hR _ rfl
  obtain ⟨a, ha, h1, h2⟩ := constituent_of_means_atom H μ hm
  exact ⟨a, Relation.ReflTransGen.head (H.mem_sub_of_mem_component hy) ha, h1, h2⟩

theorem ordMeans_entry_constituent {x : Fin n} (hp : H.partitioned x = true) {vs : List (Value D)}
    (h : OrdMeans H μ x (.tup vs)) {b : D} (hb : .atom b ∈ vs) : ConstituentOf H μ x b :=
  optMeans_present_constituent H μ (ordMeans_embed H μ hp h) (List.mem_map_of_mem hb)

end Presentation

end A002.Optional
