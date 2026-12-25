import CascadeMemory.Language.Preservation.ElementBudget

/-!
# Limited variables at some sorts and unlimited ones at others

Which variables may be quantified may differ from sort to sort; a variable allowed at two sorts holds one value at a
time.  Let `U` be a set of sorts, and let each sort `s` of `U` have a finite set `V s` of variables that are quantified
at no sort outside `U`; two sorts of `U` have the same set or have no variable of it in common.  Suppose that the
domains of the sorts with the set `V s` contain together fewer elements than `V s` on one side, or at most as many on
both sides.  Then a back-and-forth system in which the sorts of `U` use only these variables gives one in which they
use any variables (`BackForth.unlimited`).  So for finite domains the sentences with unlimited variables at the sorts
of `U` pass iff those with the variables `V s` there do, while the variables at the other sorts are as limited as
before (`carries_pooled_iff`).

With a set `V s` of its own for each sort `s` of `U`, the size of `V s` is compared with the domain of `s` alone
(`carries_unlimited_iff`).  With one set for all sorts, `n` variables suffice for two interpretations with at most `n`
elements each (`carries_polarized_iff_of_card_le`).

Which variables are used does not matter: an injective renaming of the variables, together with the sorts at which they
are allowed, changes nothing for sentences (`carries_renamed_iff`).
-/

set_option autoImplicit false

namespace Cascade.Language

open Function

variable {σ : Signature} {E E' : Type} {I : Interp σ E} {J : Interp σ E'} {X X' : Set ℕ} {W W' : Set (ℕ × σ.sort)}
  {A B : Set σ.rel} {ρ : Assign E} {ρ' : Assign E'}

/-- The elements of the domains of the sorts of `U` that have the same set of variables as `s`. -/
def pool (I : Interp σ E) (U : Set σ.sort) (V : σ.sort → Set ℕ) (s : σ.sort) : Set E :=
  {e | ∃ t ∈ U, V t = V s ∧ e ∈ I.dom t}

/-- The variables `V s` of the sorts `s` in `U` are among those of `X` that `W` allows at `s`, and `W` allows them only
at sorts of `U` with the same set of variables.  There are finitely many for each `s`; the sorts that share them have
together fewer elements than that on one side, or at most as many on both sides. -/
structure Ample (X : Set ℕ) (W : Set (ℕ × σ.sort)) (I : Interp σ E) (J : Interp σ E') (U : Set σ.sort)
    (V : σ.sort → Set ℕ) : Prop where
  mem : ∀ s ∈ U, ∀ z ∈ V s, z ∈ X ∧ (z, s) ∈ W
  own : ∀ s ∈ U, ∀ z ∈ V s, ∀ t, (z, t) ∈ W → t ∈ U ∧ V t = V s
  finite : ∀ s ∈ U, (V s).Finite
  card : ∀ s ∈ U, min (pool I U V s).encard (pool J U V s).encard < (V s).encard ∨
    max (pool I U V s).encard (pool J U V s).encard ≤ (V s).encard

variable {U : Set σ.sort} {V : σ.sort → Set ℕ} {Z : Assign E → Assign E' → Prop}

theorem Ample.swap (h : Ample X W I J U V) : Ample X W J I U V :=
  ⟨h.mem, h.own, h.finite, fun s hs => by rw [min_comm, max_comm]; exact h.card s hs⟩

/-- The variables of the sorts in `U` have values in the domains of these sorts, on both sides. -/
def InPools (I : Interp σ E) (J : Interp σ E') (U : Set σ.sort) (V : σ.sort → Set ℕ) (h : Assign E) (h' : Assign E') :
    Prop :=
  ∀ s ∈ U, ∀ z ∈ V s, (∀ e, h z = some e → e ∈ pool I U V s) ∧ ∀ e, h' z = some e → e ∈ pool J U V s

theorem AtomsPass.eq_iff (ha : AtomsPass X A B I J ρ ρ') {x y : ℕ} (hx : x ∈ X) (hy : y ∈ X) :
    (ρ x ≠ none ∧ ρ x = ρ y) ↔ (ρ' x ≠ none ∧ ρ' x = ρ' y) := by
  rw [← sat_eq_vars (I := I), ← sat_eq_vars (I := J)]
  exact ha.eq _ _ hx hy

theorem BackForth.exists_spare (hZ : BackForth X W A B I J Z) (hV : Ample X W I J U V) {h : Assign E}
    {h' : Assign E'} (hh : Z h h') (hp : InPools I J U V h h') {s : σ.sort} (hs : s ∈ U) {e : E} (he : e ∈ I.dom s) :
    ∃ z ∈ V s, ∀ e' ∈ J.dom s, Z (update h z (some e)) (update h' z (some e')) → h z = none ∨
      ∃ z' ∈ V s, update h z (some e) z' = h z ∧ update h' z (some e') z' = h' z := by
  have ha := hZ.atoms hh
  have hX {z} (hz : z ∈ V s) : z ∈ X := (hV.mem s hs z hz).1
  by_cases hc : ∃ z ∈ V s, h z = none ∨ ∃ z' ∈ V s, z' ≠ z ∧ h z' = h z
  · obtain ⟨z, hz, hc⟩ := hc
    refine ⟨z, hz, fun e' _ _ => or_iff_not_imp_left.2 fun hn => ?_⟩
    obtain ⟨z', hz', hne, h1⟩ := hc.resolve_left hn
    exact ⟨z', hz', by rw [update_of_ne hne, h1],
      by rw [update_of_ne hne]; exact ((ha.eq_iff (hX hz) (hX hz')).1 ⟨hn, h1.symm⟩).2.symm⟩
  push Not at hc
  have some' {z} (hz : z ∈ V s) : h' z ≠ none := ((ha.eq_iff (hX hz) (hX hz)).1 ⟨(hc z hz).1, rfl⟩).1
  have inj : Set.InjOn h (V s) := fun a ha b hb hab => by_contra fun hn => (hc b hb).2 a ha hn hab
  have inj' : Set.InjOn h' (V s) := fun a haV b hbV hab =>
    inj haV hbV ((ha.eq_iff (hX haV) (hX hbV)).2 ⟨some' haV, hab⟩).2
  have sub : h '' V s ⊆ some '' pool I U V s := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 (hc z hz).1
    exact ⟨a, (hp s hs z hz).1 a ha, ha.symm⟩
  have sub' : h' '' V s ⊆ some '' pool J U V s := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 (some' hz)
    exact ⟨a, (hp s hs z hz).2 a ha, ha.symm⟩
  have c := Set.encard_le_encard sub
  have c' := Set.encard_le_encard sub'
  rw [inj.encard_image, (Option.some_injective _).encard_image] at c
  rw [inj'.encard_image, (Option.some_injective _).encard_image] at c'
  have hm := max_le_iff.1 ((hV.card s hs).resolve_left (le_min c c').not_gt)
  have full : h '' V s = some '' pool I U V s := ((hV.finite s hs).image h).eq_of_subset_of_encard_le sub (by
    rw [inj.encard_image, (Option.some_injective _).encard_image]; exact hm.1)
  have full' : h' '' V s = some '' pool J U V s := ((hV.finite s hs).image h').eq_of_subset_of_encard_le sub' (by
    rw [inj'.encard_image, (Option.some_injective _).encard_image]; exact hm.2)
  obtain ⟨z, hz, hze⟩ : some e ∈ h '' V s := full ▸ ⟨e, ⟨s, hs, rfl, he⟩, rfl⟩
  refine ⟨z, hz, fun e' he' hk => .inr ⟨z, hz, by simp [hze], ?_⟩⟩
  obtain ⟨y, hy, hye⟩ : some e' ∈ h' '' V s := full' ▸ ⟨e', ⟨s, hs, rfl, he'⟩, rfl⟩
  obtain rfl | hn := eq_or_ne y z
  · simp [hye]
  have := (((hZ.atoms hk).eq_iff (hX hz) (hX hy)).2 ⟨by simp, by rw [update_self, update_of_ne hn, hye]⟩).2
  rw [update_self, update_of_ne hn, ← hze] at this
  exact (hn (inj hz hy this).symm).elim

/-- Every variable of `X'` has no value on either side, or the values it has in the smaller play, or the values that a
variable of a sort in `U` has there. -/
def Copies (X X' : Set ℕ) (U : Set σ.sort) (V : σ.sort → Set ℕ) (g h : Assign E) (g' h' : Assign E') : Prop :=
  ∀ y ∈ X', (g y = none ∧ g' y = none) ∨ (y ∈ X ∧ (∀ s ∈ U, y ∉ V s) ∧ g y = h y ∧ g' y = h' y) ∨
    ∃ s ∈ U, ∃ z ∈ V s, h z ≠ none ∧ g y = h z ∧ g' y = h' z

theorem BackForth.unlimited_forth (hZ : BackForth X W A B I J Z) (hV : Ample X W I J U V)
    (hW : ∀ x ∈ X', ∀ s, (x, s) ∈ W' → s ∈ U ∨ x ∈ X ∧ (x, s) ∈ W) {g h : Assign E} {g' h' : Assign E'} (hh : Z h h')
    (hp : InPools I J U V h h') (hc : Copies X X' U V g h g' h') {x : ℕ} (hx : x ∈ X') {s : σ.sort} (hs : (x, s) ∈ W')
    {e : E} (he : e ∈ I.dom s) :
    ∃ e' ∈ J.dom s, ∃ k k', Z k k' ∧ InPools I J U V k k' ∧
      Copies X X' U V (update g x (some e)) k (update g' x (some e')) k' := by
  have pools {z : ℕ} (hz : (z, s) ∈ W) {e' : E'} (he' : e' ∈ J.dom s) :
      InPools I J U V (update h z (some e)) (update h' z (some e')) := by
    intro t ht y hy
    obtain rfl | hn := eq_or_ne y z
    · obtain ⟨hs, hts⟩ := hV.own t ht y hy s hz
      simp only [update_self, Option.some.injEq]
      exact ⟨fun _ h => h ▸ ⟨s, hs, hts, he⟩, fun _ h => h ▸ ⟨s, hs, hts, he'⟩⟩
    · simpa only [update_of_ne hn] using hp t ht y hy
  by_cases hU : s ∈ U
  · obtain ⟨z, hz, hsp⟩ := hZ.exists_spare hV hh hp hU he
    obtain ⟨hzX, hzW⟩ := hV.mem s hU z hz
    obtain ⟨e', he', hk⟩ := hZ.forth hh z hzX s hzW e he
    refine ⟨e', he', _, _, hk, pools hzW he', fun y hy => ?_⟩
    obtain rfl | hn := eq_or_ne y x
    · exact .inr (.inr ⟨s, hU, z, hz, by simp, by simp, by simp⟩)
    simp only [update_of_ne hn]
    rcases hc y hy with h0 | ⟨h1, h2, h3⟩ | ⟨t, ht, w, hw, h1, h2, h3⟩
    · exact .inl h0
    · have : y ≠ z := fun hyz => h2 s hU (hyz ▸ hz)
      exact .inr (.inl ⟨h1, h2, by simpa only [update_of_ne this] using h3⟩)
    · obtain rfl | hwz := eq_or_ne w z
      · obtain ⟨z', hz', h4, h5⟩ := (hsp e' he' hk).resolve_left h1
        exact .inr (.inr ⟨s, hU, z', hz', h4 ▸ h1, h2.trans h4.symm, h3.trans h5.symm⟩)
      · exact .inr (.inr ⟨t, ht, w, hw, by simpa only [update_of_ne hwz] using ⟨h1, h2, h3⟩⟩)
  · obtain ⟨hxX, hxW⟩ := (hW x hx s hs).resolve_left hU
    have hxV : ∀ t ∈ U, x ∉ V t := fun t ht hxt => hU (hV.own t ht x hxt s hxW).1
    obtain ⟨e', he', hk⟩ := hZ.forth hh x hxX s hxW e he
    refine ⟨e', he', _, _, hk, pools hxW he', fun y hy => ?_⟩
    obtain rfl | hn := eq_or_ne y x
    · exact .inr (.inl ⟨hxX, hxV, by simp, by simp⟩)
    simp only [update_of_ne hn]
    refine (hc y hy).imp_right (Or.imp_right ?_)
    rintro ⟨t, ht, w, hw, h⟩
    exact ⟨t, ht, w, hw, by simpa only [update_of_ne fun h : w = x => hxV t ht (h ▸ hw)] using h⟩

theorem BackForth.unlimited (hZ : BackForth X W A B I J Z) (hV : Ample X W I J U V)
    (hW : ∀ x ∈ X', ∀ s, (x, s) ∈ W' → s ∈ U ∨ x ∈ X ∧ (x, s) ∈ W) (h : Z ρ ρ')
    (hX : ∀ y ∈ X', y ∈ X ∨ ρ y = none ∧ ρ' y = none) (h0 : ∀ s ∈ U, ∀ z ∈ V s, ρ z = none ∧ ρ' z = none) :
    ∃ Z', BackForth X' W' A B I J Z' ∧ Z' ρ ρ' := by
  refine ⟨fun g g' => ∃ h h', Z h h' ∧ InPools I J U V h h' ∧ Copies X X' U V g h g' h', ⟨?_, ?_, ?_⟩,
    ρ, ρ', h, fun s hs z hz => by simp [h0 s hs z hz], fun y hy => ?_⟩
  · rintro g g' ⟨h, h', hh, -, hc⟩
    refine (hZ.atoms hh).of_copies fun y hy => (hc y hy).imp_right ?_
    rintro (⟨h1, -, h2⟩ | ⟨s, hs, z, hz, -, h2⟩)
    exacts [⟨y, h1, h2⟩, ⟨z, (hV.mem s hs z hz).1, h2⟩]
  · rintro g g' ⟨h, h', hh, hp, hc⟩ x hx s hs e he
    exact hZ.unlimited_forth hV hW hh hp hc hx hs he
  · rintro g g' ⟨h, h', hh, hp, hc⟩ x hx s hs e' he'
    have flip {k : Assign E} {k' : Assign E'} (h : InPools I J U V k k') : InPools J I U V k' k :=
      fun s hs z hz => (h s hs z hz).symm
    have ne {k : Assign E} {k' : Assign E'} (h : Z k k') {s} (hs : s ∈ U) {z} (hz : z ∈ V s) :
        k z ≠ none ↔ k' z ≠ none := by
      simpa using (hZ.atoms h).eq_iff (hV.mem s hs z hz).1 (hV.mem s hs z hz).1
    have flipc {k g : Assign E} {k' g' : Assign E'} (h : Z k k') (hc : Copies X X' U V g k g' k') :
        Copies X X' U V g' k' g k := fun y hy => (hc y hy).imp And.symm <| Or.imp
      (fun h => ⟨h.1, h.2.1, h.2.2.symm⟩)
      fun ⟨s, hs, z, hz, h1, h2⟩ => ⟨s, hs, z, hz, (ne h hs hz).1 h1, h2.symm⟩
    obtain ⟨e, he, k', k, hk, hp', hc'⟩ := hZ.swap.unlimited_forth hV.swap hW hh (flip hp) (flipc hh hc) hx hs he'
    refine ⟨e, he, k, k', hk, fun s hs z hz => (hp' s hs z hz).symm, fun y hy => (hc' y hy).imp And.symm <| Or.imp
      (fun h => ⟨h.1, h.2.1, h.2.2.symm⟩)
      fun ⟨s, hs, z, hz, h1, h2⟩ => ⟨s, hs, z, hz, (ne hk hs hz).2 h1, h2.symm⟩⟩
  · by_cases hy' : ∃ s ∈ U, y ∈ V s
    · obtain ⟨s, hs, hz⟩ := hy'
      exact .inl (h0 s hs y hz)
    · push Not at hy'
      exact (hX y hy).symm.imp_right fun h => .inl ⟨h, hy', rfl, rfl⟩

theorem carries_pooled_iff (hI : ∀ s, (I.dom s).Finite) (hJ : ∀ s, (J.dom s).Finite) (hV : Ample X W I J U V) :
    Carries (WithinVars Set.univ {p | p.2 ∈ U ∨ p.1 ∈ X ∧ p ∈ W} A B) I Assign.empty J Assign.empty ↔
      Carries (WithinVars X W A B) I Assign.empty J Assign.empty := by
  refine ⟨fun h φ hφ => h φ ⟨hφ.1, hφ.2.mono (Set.subset_univ X) fun x hx s hs => Or.inr ⟨hx, hs⟩⟩, fun h => ?_⟩
  obtain ⟨Z, hZ, h0⟩ := (carries_within_iff hI hJ).1 h
  exact (carries_within_iff hI hJ).2 (hZ.unlimited hV (fun _ _ _ h => h) h0 (fun _ _ => .inr ⟨rfl, rfl⟩)
    fun _ _ _ _ => ⟨rfl, rfl⟩)

theorem carries_unlimited_iff (hI : ∀ s, (I.dom s).Finite) (hJ : ∀ s, (J.dom s).Finite)
    (hV : ∀ s ∈ U, ∀ z ∈ V s, z ∈ X ∧ ∀ t, (z, t) ∈ W ↔ t = s) (hf : ∀ s ∈ U, (V s).Finite)
    (hc : ∀ s ∈ U, min (I.dom s).encard (J.dom s).encard < (V s).encard ∨
      max (I.dom s).encard (J.dom s).encard ≤ (V s).encard) :
    Carries (WithinVars Set.univ {p | p.2 ∈ U ∨ p.1 ∈ X ∧ p ∈ W} A B) I Assign.empty J Assign.empty ↔
      Carries (WithinVars X W A B) I Assign.empty J Assign.empty := by
  have eq {s t} (hs : s ∈ U) (h : V t = V s) : t = s ∨ (I.dom t = ∅ ∧ J.dom t = ∅) ∨ t ∉ U := by
    by_cases ht : t ∈ U; swap
    · exact .inr (.inr ht)
    rcases (V s).eq_empty_or_nonempty with h0 | ⟨z, hz⟩
    · have := (hc t ht).resolve_left (by simp [h, h0])
      rw [h, h0, Set.encard_empty, nonpos_iff_eq_zero, ← nonpos_iff_eq_zero, max_le_iff, nonpos_iff_eq_zero,
        nonpos_iff_eq_zero, Set.encard_eq_zero, Set.encard_eq_zero] at this
      exact .inr (.inl this)
    · exact .inl (((hV s hs z hz).2 t).1 (((hV t ht z (h ▸ hz)).2 t).2 rfl))
  have pools {s} (hs : s ∈ U) : pool I U V s ⊆ I.dom s ∧ pool J U V s ⊆ J.dom s := by
    constructor <;>
    · rintro e ⟨t, ht, h, he⟩
      rcases eq hs h with rfl | ⟨h1, h2⟩ | h
      exacts [he, by simp_all, (h ht).elim]
  refine carries_pooled_iff hI hJ ⟨fun s hs z hz => ⟨(hV s hs z hz).1, ((hV s hs z hz).2 s).2 rfl⟩,
    fun s hs z hz t ht => ?_, hf, fun s hs => (hc s hs).imp (lt_of_le_of_lt ?_) (le_trans ?_)⟩
  · obtain rfl := ((hV s hs z hz).2 t).1 ht
    exact ⟨hs, rfl⟩
  · exact min_le_min (Set.encard_le_encard (pools hs).1) (Set.encard_le_encard (pools hs).2)
  · exact max_le_max (Set.encard_le_encard (pools hs).1) (Set.encard_le_encard (pools hs).2)

theorem carries_polarized_iff_of_card_le {n : ℕ} (hI : (⋃ s, I.dom s).encard ≤ n) (hJ : (⋃ s, J.dom s).encard ≤ n) :
    Carries (Polarized A B) I Assign.empty J Assign.empty ↔
      Carries (WithinVars {x | x < n} Set.univ A B) I Assign.empty J Assign.empty := by
  have fin {F : Type} {K : Interp σ F} (h : (⋃ s, K.dom s).encard ≤ n) (s) : (K.dom s).Finite :=
    (Set.finite_of_encard_le_coe h).subset (Set.subset_iUnion K.dom s)
  have card : ({x | x < n} : Set ℕ).encard = n := by
    rw [show {x | x < n} = ((Finset.range n : Finset ℕ) : Set ℕ) by ext; simp, Set.encard_coe_eq_coe_finsetCard,
      Finset.card_range]
  have sub {F : Type} {K : Interp σ F} (s) : pool K Set.univ (fun _ => {x | x < n}) s ⊆ ⋃ s, K.dom s :=
    fun _ ⟨t, _, _, h⟩ => Set.mem_iUnion.2 ⟨t, h⟩
  rw [← carries_pooled_iff (U := Set.univ) (V := fun _ => {x | x < n}) (fin hI) (fin hJ)
    ⟨fun _ _ _ h => ⟨h, trivial⟩, fun _ _ _ _ _ _ => ⟨trivial, rfl⟩, fun _ _ => Set.finite_lt_nat n, fun s _ => .inr
      (card ▸ max_le ((Set.encard_le_encard (sub s)).trans hI) ((Set.encard_le_encard (sub s)).trans hJ))⟩,
    ← withinVars_univ]
  simp

/-! ## Renaming the variables -/

theorem carries_renamed_iff (hI : ∀ s, (I.dom s).Finite) (hJ : ∀ s, (J.dom s).Finite) {f : ℕ → ℕ}
    (hf : Set.InjOn f X) :
    Carries (WithinVars (f '' X) {p | ∃ x ∈ X, f x = p.1 ∧ (x, p.2) ∈ W} A B) I Assign.empty J Assign.empty ↔
      Carries (WithinVars X W A B) I Assign.empty J Assign.empty := by
  have up {F : Type} {g h : Assign F} (hg : ∀ x ∈ X, g (f x) = h x) {x : ℕ} (hx : x ∈ X) (e : F) :
      ∀ y ∈ X, update g (f x) (some e) (f y) = update h x (some e) y := fun y hy => by
    by_cases hn : y = x
    · subst hn; simp
    · rw [update_of_ne hn, update_of_ne fun h => hn (hf hy hx h), hg y hy]
  rw [carries_within_iff hI hJ, carries_within_iff hI hJ]
  constructor
  · rintro ⟨Z, hZ, h0⟩
    refine ⟨fun h h' => ∃ g g', Z g g' ∧ (∀ x ∈ X, g (f x) = h x) ∧ ∀ x ∈ X, g' (f x) = h' x, ⟨?_, ?_, ?_⟩,
      _, _, h0, fun _ _ => rfl, fun _ _ => rfl⟩
    · rintro h h' ⟨g, g', hz, hg, hg'⟩
      exact (hZ.atoms hz).of_copies fun x hx => .inr ⟨f x, ⟨x, hx, rfl⟩, (hg x hx).symm, (hg' x hx).symm⟩
    · rintro h h' ⟨g, g', hz, hg, hg'⟩ x hx s hs e he
      obtain ⟨e', he', hk⟩ := hZ.forth hz (f x) ⟨x, hx, rfl⟩ s ⟨x, hx, rfl, hs⟩ e he
      exact ⟨e', he', _, _, hk, up hg hx e, up hg' hx e'⟩
    · rintro h h' ⟨g, g', hz, hg, hg'⟩ x hx s hs e' he'
      obtain ⟨e, he, hk⟩ := hZ.back hz (f x) ⟨x, hx, rfl⟩ s ⟨x, hx, rfl, hs⟩ e' he'
      exact ⟨e, he, _, _, hk, up hg hx e, up hg' hx e'⟩
  · rintro ⟨Z, hZ, h0⟩
    refine ⟨fun g g' => ∃ h h', Z h h' ∧ (∀ x ∈ X, g (f x) = h x) ∧ ∀ x ∈ X, g' (f x) = h' x, ⟨?_, ?_, ?_⟩,
      _, _, h0, fun _ _ => rfl, fun _ _ => rfl⟩
    · rintro g g' ⟨h, h', hz, hg, hg'⟩
      refine (hZ.atoms hz).of_copies ?_
      rintro _ ⟨x, hx, rfl⟩
      exact .inr ⟨x, hx, hg x hx, hg' x hx⟩
    · rintro g g' ⟨h, h', hz, hg, hg'⟩ _ - s ⟨x, hx, rfl, hs⟩ e he
      obtain ⟨e', he', hk⟩ := hZ.forth hz x hx s hs e he
      exact ⟨e', he', _, _, hk, up hg hx e, up hg' hx e'⟩
    · rintro g g' ⟨h, h', hz, hg, hg'⟩ _ - s ⟨x, hx, rfl, hs⟩ e' he'
      obtain ⟨e, he, hk⟩ := hZ.back hz x hx s hs e' he'
      exact ⟨e, he, _, _, hk, up hg hx e, up hg' hx e'⟩

end Cascade.Language
