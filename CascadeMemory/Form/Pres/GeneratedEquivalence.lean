import Cascade.Language.Identifications
import Cascade.Language.Preservation

/-!
# Isomorphism, route agreement and the generated equivalence

When the declarations are well formed (`wellDeclared`), isomorphic completions are identified by admissible renaming and
isolated leaves (`generated_of_iso`), and that identification is strictly larger than isomorphism
(`generated_not_iso`). It is also all of route agreement when containment is sound, no interior is open, every
referent is settled and every connection of the two completions runs between owned leaves (`generated_iff_agree_route`).
`TwoLoops` is a presentation with an open holder on which route agreement is strictly larger.
-/

set_option autoImplicit false

namespace Cascade.Form.Pres

open _root_.Form _root_.Form.Pres Language Language.Completions

variable {P : Pres} {G H : Comp}

theorem termB_lt : ∀ {k o x : ℕ}, P.termB k o = true → x ∈ P.upsF k o → x ≠ o → ∃ j < k, P.termB j x = true
  | 0, o, x, _, hx, hne => absurd (by simpa [upsF] using hx) hne
  | k + 1, o, x, h, hx, hne => by
    cases hp : P.parentOf o with
    | none => exact absurd (by simpa [upsF, hp] using hx) hne
    | some w =>
      simp only [termB, hp] at h
      have hx : x ∈ P.upsF k w := by simpa [upsF, hp, hne] using hx
      by_cases hw : x = w
      · exact ⟨k, k.lt_succ_self, hw ▸ h⟩
      · obtain ⟨j, hj, hx⟩ := termB_lt h hx hw
        exact ⟨j, hj.trans k.lt_succ_self, hx⟩

theorem ups_antisymm (ht : P.term = true) {x y : ℕ} (hx : x ∈ P.refs) (hxy : y ∈ P.ups x) (hyx : x ∈ P.ups y) :
    x = y := by
  suffices ∀ k ≤ P.refs.length, ∀ x y, P.termB k x = true → y ∈ P.ups x → x ∈ P.ups y → x = y from
    this _ le_rfl x y (by simp only [term, List.all_eq_true] at ht; exact ht x hx) hxy hyx
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk x y h hxy hyx
    by_contra hne
    rw [ups, P.upsF_stable k x h _ hk] at hxy
    obtain ⟨j, hj, hy⟩ := termB_lt h hxy (Ne.symm hne)
    exact hne (ih j hj (hj.le.trans hk) y x hy hyx (by rwa [ups, P.upsF_stable k x h _ hk])).symm

theorem owner_eq (ht : P.term = true) (hG : P.Completes G) {a b : ℕ} (ha : a ∈ G.leaves)
    (h : ∀ x, P.den G x a ↔ P.den H x b) : G.owner a = H.owner b := by
  cases ho : G.owner a with
  | none =>
    cases ho' : H.owner b with
    | none => rfl
    | some o' => obtain ⟨o, h₁, -⟩ := (h o').2 ⟨o', ho', P.self_mem_ups _⟩; simp [ho] at h₁
  | some o =>
    obtain ⟨o', ho', h₁⟩ := (h o).1 ⟨o, ho, P.self_mem_ups _⟩
    obtain ⟨o'', ho'', h₂⟩ := (h o').2 ⟨o', ho', P.self_mem_ups _⟩
    cases ho.symm.trans ho''
    rw [ho', ups_antisymm ht (P.mem_refs_of_isHolder (hG.own a ha o ho).1) h₂ h₁]

theorem generated_of_iso (hP : P.wellDeclared = true) (hG : P.Completes G) (hH : P.Completes H)
    (f : Iso (compInterp P G) (compInterp P H)) : P.Generated G H := by
  have hl : ∀ a, f.equiv a ∈ H.leaves ↔ a ∈ G.leaves := f.dom_iff CSort.leaf
  have hE : ∀ a b, (f.equiv a, f.equiv b) ∈ H.E ↔ (a, b) ∈ G.E := fun a b => f.holds_iff CRel.edge [a, b]
  have hd : ∀ x a, a ∈ G.leaves → (P.den G x a ↔ P.den H x (f.equiv a)) := fun x a ha => by
    have : f.equiv a ∈ H.leaves ∧ _ ↔ a ∈ G.leaves ∧ _ := f.holds_iff (CRel.den x) [a]
    simpa [ha, (hl a).2 ha] using this.symm
  have ho : ∀ a ∈ G.leaves, G.owner a = H.owner (f.equiv a) := fun a ha =>
    owner_eq (P.wellDeclared_term hP) hG ha fun x => hd x a ha
  have hok : RenameOK P G f.equiv f.equiv.symm := ⟨fun a _ => f.equiv.symm_apply_apply a, fun a ha o hao hp =>
    ((hH.own _ ((hl a).2 ha) o (ho a ha ▸ hao)).2 hp).trans ((hG.own a ha o hao).2 hp).symm⟩
  have hR := rename_completes hG hok
  refine .trans _ _ _ (.rel _ _ ⟨hG, hR, .inl ⟨_, _, hok, rfl⟩⟩) (.rel _ _ ⟨hR, hH, .inr ⟨?_, ?_, ?_⟩⟩)
  · rintro ⟨a, b⟩
    obtain ⟨a, rfl⟩ := f.equiv.surjective a
    obtain ⟨b, rfl⟩ := f.equiv.surjective b
    simp [rename, hE]
  · intro e he
    obtain ⟨e, h, rfl⟩ := List.mem_map.1 he
    simp [rename, ho _ (hG.edges e h).1, ho _ (hG.edges e h).2]
  · intro x
    simp only [rename, List.mem_map, exists_exists_and_eq_and]
    constructor
    · rintro ⟨a, ha, h⟩
      exact ⟨_, (hl a).2 ha, (hd x a ha).1 ((den_rename hok ha).1 h)⟩
    · rintro ⟨b, hb, h⟩
      obtain ⟨a, rfl⟩ := f.equiv.surjective b
      exact ⟨a, (hl a).1 hb, (den_rename hok ((hl a).1 hb)).2 ((hd x a ((hl a).1 hb)).2 h)⟩

theorem generated_not_iso : OneHolder.P.Generated OneHolder.G₂ OneHolder.G₁ ∧
    IsEmpty (Iso (compInterp OneHolder.P OneHolder.G₂) (compInterp OneHolder.P OneHolder.G₁)) := by
  refine ⟨renamed_lt_generated.1, ⟨fun f => ?_⟩⟩
  have h : ∀ a ∈ [7, 8], f.equiv a ∈ [7] := fun a => (f.dom_iff CSort.leaf a).2
  have := (List.mem_singleton.1 (h 7 (by simp))).trans (List.mem_singleton.1 (h 8 (by simp))).symm
  exact absurd (f.equiv.injective this) (by decide)

theorem generated_iff_agree_route (hs : P.struct = true) (hopen : P.openI = []) (hset : P.unsettled = [])
    (hG : P.Completes G) (hH : P.Completes H) (hGo : ∀ e ∈ G.E, G.owner e.1 ≠ none ∧ G.owner e.2 ≠ none)
    (hHo : ∀ e ∈ H.E, H.owner e.1 ≠ none ∧ H.owner e.2 ≠ none) :
    P.Generated G H ↔ Agreement.Agree (routeObs P) G H := by
  refine ⟨agree_route_of_generated, fun h => .rel _ _ ⟨hG, hH, .inr ?_⟩⟩
  have hpt : ∀ {K : Comp}, P.Completes K → ∀ a ∈ K.leaves, K.owner a ≠ none →
      K.owner a = some a ∧ a ∈ P.refs ∧ P.isPoint a = true := fun {K} hK a ha hn => by
    obtain ⟨o, ho⟩ := Option.ne_none_iff_exists'.1 hn
    obtain ⟨h₁, h₂⟩ := hK.own a ha o ho
    have hp : P.isPoint o = true := by simp_all [isHolder, isPoint]
    cases h₂ hp
    exact ⟨ho, P.mem_refs_of_isHolder h₁, hp⟩
  have key : ∀ {K L : Comp}, P.Completes K → P.Completes L → (∀ e ∈ K.E, K.owner e.1 ≠ none ∧ K.owner e.2 ≠ none) →
      (∀ e ∈ L.E, L.owner e.1 ≠ none ∧ L.owner e.2 ≠ none) → Agreement.Agree (routeObs P) K L →
      ∀ e ∈ K.E, e ∈ L.E ∧ K.owner e.1 = L.owner e.1 ∧ K.owner e.2 = L.owner e.2 := by
    rintro K L hK hL hKo hLo h ⟨a, b⟩ he
    obtain ⟨ha, -, pa⟩ := hpt hK a (hK.edges _ he).1 (hKo _ he).1
    obtain ⟨hb, -, pb⟩ := hpt hK b (hK.edges _ he).2 (hKo _ he).2
    obtain ⟨a', b', k, ⟨x, hx, o, ho, hxo⟩, ⟨y, hy, o', ho', hyo⟩, h1, h2, w⟩ :=
      (agree_route_iff.1 h [a] [b] 1).1 ⟨a, b, 1, ⟨a, by simp, a, ha, P.self_mem_ups _⟩,
        ⟨b, by simp, b, hb, P.self_mem_ups _⟩, le_rfl, le_rfl, .cons he (.nil _)⟩
    obtain rfl : k = 1 := by omega
    have he' : (a', b') ∈ L.E := by cases w with | cons h w => cases w; exact h
    obtain ⟨ha', ra, -⟩ := hpt hL a' (hL.edges _ he').1 (hLo _ he').1
    obtain ⟨hb', rb, -⟩ := hpt hL b' (hL.edges _ he').2 (hLo _ he').2
    cases ho.symm.trans ha'
    cases ho'.symm.trans hb'
    cases List.mem_singleton.1 hx
    cases List.mem_singleton.1 hy
    cases P.point_bottom hs ra hxo pa
    cases P.point_bottom hs rb hyo pb
    exact ⟨he', ha.trans ha'.symm, hb.trans hb'.symm⟩
  refine ⟨fun e => ⟨fun he => (key hG hH hGo hHo h e he).1, fun he =>
    (key hH hG hHo hGo ((Agreement.agree_equivalence _).symm h) e he).1⟩,
    fun e he => (key hG hH hGo hHo h e he).2, fun x => ?_⟩
  exact ⟨fun ⟨a, ha, hd⟩ => hH.pres x (den_mem_refs hs hG ha hd) (by simp [hset]),
    fun ⟨a, ha, hd⟩ => hG.pres x (den_mem_refs hs hH ha hd) (by simp [hset])⟩

end Cascade.Form.Pres
