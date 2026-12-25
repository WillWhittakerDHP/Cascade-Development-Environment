import CascadeMemory.Histories.RunGrouping.Runs

/-!
# The least that must be kept of the admitted gap sets and histories

For a class of questions about the gap set, the coarsest summary of a family of gap sets is the tuple of its answer
fields.  Two families are identified by it when they agree on the following.

* Which facts "these observations are in one run" can hold together: exactly the minimal gap sets
  (`Withdrawal.Grounds.survives_iff_minimals_eq`, with gap sets for grounds: the facts hold together in a member
  disjoint from the gaps between the observations concerned).
* Which facts "these are in different runs" can hold together: exactly the maximal ones (`apart_iff_maximal`).
* Both kinds mixed, or whether any member remains after such facts are added: the whole family (`mixed_iff_eq`).

When observations are added the gap sets no longer suffice, and the least data are histories.  Say that `V` absorbs `U`
(`Absorbs`) if it is on whenever `U` is and still separates every two times that `U` separates.  In a finite window, two
sets of histories leave the same gap sets after every choice of added observations exactly when they have the same
unabsorbed members (`refined_gaps_iff_unabsorbed`, where `s` lists the earlier observations `t` and the added ones).  An
added observation updates them by deletion: those off at the observed time go and no others come in
(`unabsorbed_observe`).
-/

set_option autoImplicit false

namespace Cascade.Histories.RunGrouping

open Set

theorem maximal_eq_iff {α : Type*} [PartialOrder α] [Finite α] (A B : Set α) :
    {a | Maximal (· ∈ A) a} = {b | Maximal (· ∈ B) b} ↔ (∀ a ∈ A, ∃ b ∈ B, a ≤ b) ∧ ∀ b ∈ B, ∃ a ∈ A, b ≤ a := by
  have top : ∀ (C : Set α), ∀ c ∈ C, ∃ m, c ≤ m ∧ Maximal (· ∈ C) m := fun C c hc => C.toFinite.exists_le_maximal hc
  have sub : ∀ C D : Set α, (∀ a ∈ C, ∃ b ∈ D, a ≤ b) → (∀ b ∈ D, ∃ a ∈ C, b ≤ a) →
      {a | Maximal (· ∈ C) a} ⊆ {b | Maximal (· ∈ D) b} := by
    intro C D h1 h2 a ha
    obtain ⟨b, hb, hab⟩ := h1 a ha.prop
    obtain ⟨c, hc, hbc⟩ := h2 b hb
    obtain rfl := hab.antisymm (hbc.trans (ha.le_of_ge hc (hab.trans hbc)))
    refine ⟨hb, fun d hd had => ?_⟩
    obtain ⟨e, he, hde⟩ := h2 d hd
    exact hde.trans (ha.le_of_ge he (had.trans hde))
  refine ⟨fun h => ⟨fun a ha => ?_, fun b hb => ?_⟩, fun h => Subset.antisymm (sub A B h.1 h.2) (sub B A h.2 h.1)⟩
  · obtain ⟨m, h1, h2⟩ := top A a ha
    exact ⟨m, ((Set.ext_iff.1 h m).1 h2).prop, h1⟩
  · obtain ⟨m, h1, h2⟩ := top B b hb
    exact ⟨m, ((Set.ext_iff.1 h m).2 h2).prop, h1⟩

section Families

variable {n : ℕ} (𝒢 ℋ : Set (Set (Fin n)))

theorem apart_iff_maximal : (∀ D, (∃ G ∈ 𝒢, D ⊆ G) ↔ ∃ G ∈ ℋ, D ⊆ G) ↔
    {G | Maximal (· ∈ 𝒢) G} = {G | Maximal (· ∈ ℋ) G} := by
  rw [maximal_eq_iff]
  exact ⟨fun h => ⟨fun G hG => (h G).1 ⟨G, hG, le_rfl⟩, fun G hG => (h G).2 ⟨G, hG, le_rfl⟩⟩,
    fun h D => ⟨fun ⟨G, hG, hD⟩ => let ⟨K, hK, l⟩ := h.1 G hG; ⟨K, hK, hD.trans l⟩,
      fun ⟨G, hG, hD⟩ => let ⟨K, hK, l⟩ := h.2 G hG; ⟨K, hK, hD.trans l⟩⟩⟩

theorem mixed_iff_eq : (∀ S D, (∃ G ∈ 𝒢, Disjoint G S ∧ D ⊆ G) ↔ ∃ G ∈ ℋ, Disjoint G S ∧ D ⊆ G) ↔ 𝒢 = ℋ := by
  refine ⟨fun h => ?_, fun h => h ▸ fun _ _ => Iff.rfl⟩
  have (G : Set (Fin n)) (𝒦 : Set (Set (Fin n))) : (∃ K ∈ 𝒦, Disjoint K Gᶜ ∧ G ⊆ K) ↔ G ∈ 𝒦 :=
    ⟨fun ⟨K, hK, h1, h2⟩ => (disjoint_compl_right_iff_subset.1 h1).antisymm h2 ▸ hK,
      fun hG => ⟨G, hG, disjoint_compl_right, le_rfl⟩⟩
  ext G
  rw [← this G 𝒢, ← this G ℋ]
  exact h _ _

end Families

variable {T : Type*} [LinearOrder T]

/-- `V` is on whenever `U` is, and is off somewhere between any two on times of `U` between which `U` is.  So each run
of `U` lies in a run of `V`, and different runs in different ones. -/
def Absorbs (V U : Set T) : Prop :=
  U ⊆ V ∧ ∀ a ∈ U, ∀ b ∈ U, (∃ x ∈ Ioo a b, x ∉ U) → ∃ x ∈ Ioo a b, x ∉ V

/-- The members of `H` that no other member absorbs. -/
def unabsorbed (H : Set (Set T)) : Set (Set T) := {U ∈ H | ∀ V ∈ H, Absorbs V U → V = U}

theorem unabsorbed_observe (H : Set (Set T)) (s : T) :
    unabsorbed {U ∈ H | s ∈ U} = {U ∈ unabsorbed H | s ∈ U} := by
  ext U
  exact ⟨fun ⟨⟨h1, h2⟩, h⟩ => ⟨⟨h1, fun V hV hA => h V ⟨hV, hA.1 h2⟩ hA⟩, h2⟩,
    fun ⟨⟨h1, h⟩, h2⟩ => ⟨⟨h1, h2⟩, fun V hV hA => h V hV.1 hA⟩⟩

theorem refined_gaps_iff_unabsorbed [Finite T] {n : ℕ} {t : Fin (n + 1) → T} {H K : Set (Set T)}
    (hH : ∀ U ∈ H, ∀ i, t i ∈ U) (hK : ∀ U ∈ K, ∀ i, t i ∈ U) :
    (∀ (m : ℕ) (s : Fin (m + 1) → T), StrictMono s → range t ⊆ range s →
        (gaps · s) '' {U ∈ H | ∀ i, s i ∈ U} = (gaps · s) '' {U ∈ K | ∀ i, s i ∈ U}) ↔
      unabsorbed H = unabsorbed K := by
  let po : PartialOrder (Set T) :=
    { le := fun U V => Absorbs V U
      lt := fun U V => Absorbs V U ∧ ¬Absorbs U V
      lt_iff_le_not_ge := fun _ _ => Iff.rfl
      le_refl := fun U => ⟨le_rfl, fun _ _ _ _ h => h⟩
      le_trans := fun U V W h1 h2 => ⟨h1.1.trans h2.1, fun a ha b hb h =>
        h2.2 a (h1.1 ha) b (h1.1 hb) (h1.2 a ha b hb h)⟩
      le_antisymm := fun U V h1 h2 => h1.1.antisymm h2.1 }
  have hmax : ∀ H : Set (Set T), unabsorbed H = {U | @Maximal _ po.toLE (· ∈ H) U} := fun H => by
    ext U
    exact ⟨fun h => ⟨h.1, fun V hV hA => by rw [h.2 V hV hA]⟩,
      fun h => ⟨h.1, fun V hV hA => po.le_antisymm _ _ (h.2 hV hA) hA⟩⟩
  rw [hmax, hmax, @maximal_eq_iff _ po]
  -- Observing every on time of `U` finds an absorbing history.
  have fwd : ∀ H K : Set (Set T), (∀ U ∈ H, ∀ i, t i ∈ U) → (∀ (m : ℕ) (s : Fin (m + 1) → T), StrictMono s →
      range t ⊆ range s → (gaps · s) '' {U ∈ H | ∀ i, s i ∈ U} ⊆ (gaps · s) '' {U ∈ K | ∀ i, s i ∈ U}) →
      ∀ U ∈ H, ∃ V ∈ K, Absorbs V U := by
    intro H K hH h U hU
    let F := U.toFinite.toFinset
    have hF : F.card ≠ 0 := Finset.card_ne_zero.2 ⟨t 0, by simpa [F] using hH U hU 0⟩
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hF
    let s : Fin (m + 1) → T := F.orderEmbOfFin hm
    have hs : StrictMono s := (F.orderEmbOfFin hm).strictMono
    have hsr : range s = U := by simp [s, F]
    obtain ⟨V, ⟨hV, hsV⟩, e⟩ := h m s hs (by rintro _ ⟨i, rfl⟩; exact hsr ▸ hH U hU i)
      ⟨U, ⟨hU, fun i => hsr ▸ mem_range_self i⟩, rfl⟩
    refine ⟨V, hV, by rw [← hsr]; rintro _ ⟨i, rfl⟩; exact hsV i, ?_⟩
    rintro a ha b hb ⟨x, hx, hxU⟩
    obtain ⟨i, rfl⟩ : a ∈ range s := hsr ▸ ha
    obtain ⟨j, rfl⟩ : b ∈ range s := hsr ▸ hb
    have hij := (hs.lt_iff_lt.1 (hx.1.trans hx.2)).le
    have h1 := (mem_run_iff hs (fun i => hsr ▸ mem_range_self i : ∀ i, s i ∈ U) hij).not.1
      fun h => hxU (h (mem_uIcc.2 (Or.inl ⟨hx.1.le, hx.2.le⟩)))
    dsimp only at e
    rw [← e, ← mem_run_iff hs hsV hij, mem_ordConnectedComponent, not_subset,
      uIcc_of_le (hs.monotone hij)] at h1
    obtain ⟨y, hy, hyV⟩ := h1
    exact ⟨y, ⟨hy.1.lt_of_ne fun e => hyV (e ▸ hsV i), hy.2.lt_of_ne fun e => hyV (e ▸ hsV j)⟩, hyV⟩
  have bwd : ∀ H K : Set (Set T), (∀ U ∈ H, ∃ V ∈ K, Absorbs V U) → ∀ (m : ℕ) (s : Fin (m + 1) → T),
      (gaps · s) '' {U ∈ H | ∀ i, s i ∈ U} ⊆ (gaps · s) '' {U ∈ K | ∀ i, s i ∈ U} := by
    rintro H K h m s _ ⟨U, ⟨hU, hsU⟩, rfl⟩
    obtain ⟨V, hV, hA⟩ := h U hU
    refine ⟨V, ⟨hV, fun i => hA.1 (hsU i)⟩, Subset.antisymm ?_ fun i hi => hA.2 _ (hsU _) _ (hsU _) hi⟩
    rintro i ⟨x, hx, hxV⟩
    exact ⟨x, hx, fun h => hxV (hA.1 h)⟩
  exact ⟨fun h => ⟨fwd H K hH fun m s hs ht => (h m s hs ht).subset,
      fwd K H hK fun m s hs ht => (h m s hs ht).superset⟩,
    fun h m s _ _ => Subset.antisymm (bwd H K h.1 m s) (bwd K H h.2 m s)⟩

end Cascade.Histories.RunGrouping
