import Form.Ops.Frame

/-!
# Form.Ops.Revise — evidence, scope and normalization on a fixed declared tree

Evidence restricts the family exactly (`observePresent_iff`, `observeAbsent_iff`, `establish_iff`); scope revision widens or narrows it (`declarePossible_sup`, `openBnd_sup`, `closeB_sub`, `withdrawPossible_sub`); normalization leaves it unchanged (`normalize_iff`).

Part of the operations on presentations; `Form.Ops` imports all of them.
-/

namespace Form
namespace Pres

/-! ### Scope operations -/

/-- Claim the boundary of `x` closed (scope narrowing). -/
def closeB (P : Pres) (x : Nat) : Pres := { P with closedB := x :: P.closedB }

/-- **Scope revision**: open the boundary of `x` (removing its closure claim). -/
def openBnd (P : Pres) (x : Nat) : Pres := { P with closedB := P.closedB.filter (· != x) }

/-- **Scope declaration**: permit the referent-level connection `d` (authorizing the closed
crossings that separate its referents).  This is not evidence. -/
def declarePossible (P : Pres) (d : Edge) : Pres := { P with possible := d :: P.possible }

/-- **Scope narrowing**: withdraw a permitted referent-level connection. -/
def withdrawPossible (P : Pres) (d : Edge) : Pres := { P with possible := P.possible.erase d }

/-! ### Evidence operations -/

/-- Evidence: the referent-level connection `e` is established absent. -/
def observeAbsent (P : Pres) (e : Edge) : Pres := { P with excluded := e :: P.excluded }

/-- Evidence: the referent-level connection `e` is established present.  It grants no
permission: the declared scope is unchanged. -/
def observePresent (P : Pres) (e : Edge) : Pres := { P with known := e :: P.known }

/-- Evidence: the referent `x` exists. -/
def establish (P : Pres) (x : Nat) : Pres := { P with unsettled := P.unsettled.filter (· != x) }

/-- Referents whose existence is entailed by known connections (they or a part of theirs is an
endpoint of a known connection). -/
def entailedB (P : Pres) (x : Nat) : Bool :=
  P.known.any (fun e => decide (x ∈ P.ups e.1) || decide (x ∈ P.ups e.2))

/-- **Normalization**: record the existence entailed by the evidence. -/
def normalize (P : Pres) : Pres := { P with unsettled := P.unsettled.filter (fun x => !P.entailedB x) }

theorem frame_closeB (P : Pres) (x : Nat) : SameFrame P (P.closeB x) := ⟨rfl, rfl, rfl, rfl⟩
theorem frame_openBnd (P : Pres) (x : Nat) : SameFrame P (P.openBnd x) := ⟨rfl, rfl, rfl, rfl⟩
theorem frame_declarePossible (P : Pres) (d : Edge) : SameFrame P (P.declarePossible d) :=
  ⟨rfl, rfl, rfl, rfl⟩
theorem frame_withdrawPossible (P : Pres) (d : Edge) : SameFrame P (P.withdrawPossible d) :=
  ⟨rfl, rfl, rfl, rfl⟩
theorem frame_observeAbsent (P : Pres) (e : Edge) : SameFrame P (P.observeAbsent e) :=
  ⟨rfl, rfl, rfl, rfl⟩
theorem frame_observePresent (P : Pres) (e : Edge) : SameFrame P (P.observePresent e) :=
  ⟨rfl, rfl, rfl, rfl⟩
theorem tree_establish (P : Pres) (x : Nat) : SameTree P (P.establish x) := ⟨rfl, rfl, rfl⟩
theorem tree_normalize (P : Pres) : SameTree P P.normalize := ⟨rfl, rfl, rfl⟩

/-- Closing a boundary is a restriction. -/
theorem closeB_sub {P : Pres} {x : Nat} {G : Comp} (hG : (P.closeB x).Completes G) :
    P.Completes G :=
  sub_of_frame (frame_closeB P x)
    (fun _ _ _ _ hl => lic_mono (frame_closeB P x).tree (fun e he => he)
      (fun y hy => List.mem_cons_of_mem _ hy) (fun d hd => hd) hl)
    (kn_of_frame (frame_closeB P x) (fun e he => he)) hG

/-- Withdrawing a permitted connection is a restriction. -/
theorem withdrawPossible_sub {P : Pres} {d : Edge} {G : Comp}
    (hG : (P.withdrawPossible d).Completes G) : P.Completes G :=
  sub_of_frame (frame_withdrawPossible P d)
    (fun _ _ _ _ hl => lic_mono (frame_withdrawPossible P d).tree (fun e he => he)
      (fun y hy => hy) (fun d' hd => List.mem_of_mem_erase hd) hl)
    (kn_of_frame (frame_withdrawPossible P d) (fun e he => he)) hG

/-- Opening a boundary is a widening (scope revision): every old completion remains. -/
theorem openBnd_sup {P : Pres} {x : Nat} {G : Comp} (hG : P.Completes G) :
    (P.openBnd x).Completes G := by
  have hf := frame_openBnd P x
  refine ⟨hG.edges, fun a ha o ho => by rw [hf.isHolder, hf.isPoint]; exact hG.own a ha o ho,
    fun y hy hm => ?_, fun e he => ?_, fun e he => ?_⟩
  · obtain ⟨a, ha, hd⟩ := hG.pres y hy hm; exact ⟨a, ha, (hf.den G y a).2 hd⟩
  · exact lic_mono (P := P.openBnd x) (Q := P) ⟨rfl, rfl, rfl⟩ (fun e he => he)
      (fun y hy => (List.mem_filter.1 hy).1) (fun d hd => hd) (hG.lic e he)
  · obtain ⟨f, hf', h1, h2⟩ := hG.kn e he
    exact ⟨f, hf', (hf.den G _ _).2 h1, (hf.den G _ _).2 h2⟩

/-- Declaring a permitted connection is a widening (scope revision). -/
theorem declarePossible_sup {P : Pres} {d : Edge} {G : Comp} (hG : P.Completes G) :
    (P.declarePossible d).Completes G := by
  have hf := frame_declarePossible P d
  refine ⟨hG.edges, fun a ha o ho => by rw [hf.isHolder, hf.isPoint]; exact hG.own a ha o ho,
    fun y hy hm => ?_, fun e he => ?_, fun e he => ?_⟩
  · obtain ⟨a, ha, hd⟩ := hG.pres y hy hm; exact ⟨a, ha, (hf.den G y a).2 hd⟩
  · exact lic_mono (P := P.declarePossible d) (Q := P) ⟨rfl, rfl, rfl⟩ (fun e he => he)
      (fun y hy => hy) (fun d' hd => List.mem_cons_of_mem _ hd) (hG.lic e he)
  · obtain ⟨f, hf', h1, h2⟩ := hG.kn e he
    exact ⟨f, hf', (hf.den G _ _).2 h1, (hf.den G _ _).2 h2⟩

theorem fieldA_openBnd {P : Pres} {x : Nat} (S T : List Nat) (ℓ : Nat) :
    P.fieldA S T ℓ ⊆ (P.openBnd x).fieldA S T ℓ := by
  rintro b ⟨G, hG, hb⟩
  refine ⟨G, openBnd_sup hG, ?_⟩
  have : (P.openBnd x).Ans G S T ℓ ↔ P.Ans G S T ℓ := by
    simp only [Ans, (frame_openBnd P x).den]
  rw [this]; exact hb

/-- **Observing a presence is exactly a restriction**: the new family is the old family
intersected with "the connection is realized".  No condition on how the connection is permitted
in `P` (declared or through open boundaries) is needed, because evidence grants no permission. -/
theorem observePresent_iff {P : Pres} {e : Edge} {G : Comp} :
    (P.observePresent e).Completes G ↔ P.Completes G ∧ P.Realizes G e := by
  have hf := frame_observePresent P e
  have hl : ∀ oa oc, (P.observePresent e).lic oa oc = P.lic oa oc :=
    lic_congr hf.tree rfl rfl rfl
  constructor
  · intro hG
    refine ⟨sub_of_frame hf (fun oa oc _ _ h => (hl oa oc) ▸ h)
      (kn_of_frame hf (fun e' he' => List.mem_cons_of_mem _ he')) hG, ?_⟩
    obtain ⟨f, hf', h1, h2⟩ := hG.kn e (List.mem_cons_self ..)
    exact ⟨f, hf', (hf.den G _ _).1 h1, (hf.den G _ _).1 h2⟩
  · rintro ⟨hG, hr⟩
    refine completes_of_scope hf hl hG (fun e' he' => ?_)
    rcases List.mem_cons.1 he' with rfl | he'
    · exact hr
    · exact hG.kn e' he'

theorem observePresent_sub {P : Pres} {e : Edge} {G : Comp}
    (hG : (P.observePresent e).Completes G) : P.Completes G := (observePresent_iff.1 hG).1

/-- **Observing an absence is exactly a restriction**: the new family is the old family
intersected with "no connection realizes `e`". -/
theorem observeAbsent_iff {P : Pres} {e : Edge} {G : Comp} :
    (P.observeAbsent e).Completes G ↔ P.Completes G ∧ ∀ f ∈ G.E, ¬ (P.den G e.1 f.1 ∧ P.den G e.2 f.2) := by
  have hf := frame_observeAbsent P e
  have hlic : ∀ oa oc, (P.observeAbsent e).lic oa oc = true ↔
      P.lic oa oc = true ∧ ¬ (e.1 ∈ P.upsO oa ∧ e.2 ∈ P.upsO oc) := by
    intro oa oc
    rw [lic_iff, lic_iff]
    simp only [hf.upsO, hf.ups]
    simp only [observeAbsent, List.mem_cons]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨fun ⟨e', he', ha, hb⟩ => h1 ⟨e', Or.inr he', ha, hb⟩, h2⟩,
        fun ⟨ha, hb⟩ => h1 ⟨e, Or.inl rfl, ha, hb⟩⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨fun ⟨e', he', ha, hb⟩ => ?_, h2⟩
      rcases he' with rfl | he'
      · exact h3 ⟨ha, hb⟩
      · exact h1 ⟨e', he', ha, hb⟩
  constructor
  · intro hG
    refine ⟨sub_of_frame hf (fun oa oc _ _ h => ((hlic oa oc).1 h).1)
      (kn_of_frame hf (fun e' he' => he')) hG, fun f hf' ⟨h1, h2⟩ => ?_⟩
    have := ((hlic _ _).1 (hG.lic f hf')).2
    exact this ⟨(P.den_iff_upsO G _ _).1 h1, (P.den_iff_upsO G _ _).1 h2⟩
  · rintro ⟨hG, hn⟩
    refine ⟨hG.edges, fun a ha o ho => by rw [hf.isHolder, hf.isPoint]; exact hG.own a ha o ho,
      fun y hy hm => ?_, fun f hf' => ?_, fun e' he' => ?_⟩
    · obtain ⟨a, ha, hd⟩ := hG.pres y hy hm; exact ⟨a, ha, (hf.den G y a).2 hd⟩
    · refine (hlic _ _).2 ⟨hG.lic f hf', fun ⟨h1, h2⟩ => hn f hf' ⟨?_, ?_⟩⟩
      · exact (P.den_iff_upsO G _ _).2 h1
      · exact (P.den_iff_upsO G _ _).2 h2
    · obtain ⟨f, hf', h1, h2⟩ := hG.kn e' he'
      exact ⟨f, hf', (hf.den G _ _).2 h1, (hf.den G _ _).2 h2⟩

theorem observeAbsent_sub {P : Pres} {e : Edge} {G : Comp} (hG : (P.observeAbsent e).Completes G) :
    P.Completes G := (observeAbsent_iff.1 hG).1

/-- **Existence evidence is exactly a restriction**: the new family is the old family intersected
with "`x` has a leaf". -/
theorem establish_iff {P : Pres} {x : Nat} (hx : x ∈ P.refs) {G : Comp} :
    (P.establish x).Completes G ↔ P.Completes G ∧ ∃ a ∈ G.leaves, P.den G x a := by
  have ht := tree_establish P x
  have hl : ∀ oa oc, (P.establish x).lic oa oc = P.lic oa oc := lic_congr ht rfl rfl rfl
  have hm : ∀ y, y ∈ (P.establish x).unsettled ↔ y ∈ P.unsettled ∧ y ≠ x := by
    intro y; simp [establish]
  constructor
  · intro hG
    refine ⟨⟨hG.edges, fun a ha o ho => by rw [← ht.isHolder, ← ht.isPoint]; exact hG.own a ha o ho,
      fun y hy hy' => ?_, fun e he => by rw [← hl]; exact hG.lic e he, fun e he => ?_⟩, ?_⟩
    · obtain ⟨a, ha, hd⟩ := hG.pres y hy (fun h => hy' ((hm y).1 h).1)
      exact ⟨a, ha, (ht.den G y a).1 hd⟩
    · obtain ⟨f, hf, h1, h2⟩ := hG.kn e he
      exact ⟨f, hf, (ht.den G _ _).1 h1, (ht.den G _ _).1 h2⟩
    · obtain ⟨a, ha, hd⟩ := hG.pres x hx (fun h => ((hm x).1 h).2 rfl)
      exact ⟨a, ha, (ht.den G x a).1 hd⟩
  · rintro ⟨hG, a, ha, hd⟩
    refine ⟨hG.edges, fun a ha o ho => by rw [ht.isHolder, ht.isPoint]; exact hG.own a ha o ho,
      fun y hy hy' => ?_, fun e he => by rw [hl]; exact hG.lic e he, fun e he => ?_⟩
    · by_cases hyx : y = x
      · subst hyx; exact ⟨a, ha, (ht.den G y a).2 hd⟩
      · have : y ∉ P.unsettled := fun h => hy' ((hm y).2 ⟨h, hyx⟩)
        obtain ⟨b, hb, hdb⟩ := hG.pres y hy this
        exact ⟨b, hb, (ht.den G y b).2 hdb⟩
    · obtain ⟨f, hf, h1, h2⟩ := hG.kn e he
      exact ⟨f, hf, (ht.den G _ _).2 h1, (ht.den G _ _).2 h2⟩

/-- **Normalization changes no completion**: existence entailed by known connections holds in
every completion already. -/
theorem normalize_iff {P : Pres} (hs : P.struct = true) {G : Comp} :
    P.normalize.Completes G ↔ P.Completes G := by
  have ht := tree_normalize P
  have hl : ∀ oa oc, P.normalize.lic oa oc = P.lic oa oc := lic_congr ht rfl rfl rfl
  constructor
  · intro hG
    refine ⟨hG.edges, fun a ha o ho => by rw [← ht.isHolder, ← ht.isPoint]; exact hG.own a ha o ho,
      fun y hy hy' => ?_, fun e he => by rw [← hl]; exact hG.lic e he, fun e he => ?_⟩
    · have : y ∉ P.normalize.unsettled := by
        simp only [normalize, List.mem_filter, not_and]; intro h; exact absurd h hy'
      obtain ⟨a, ha, hd⟩ := hG.pres y hy this
      exact ⟨a, ha, (ht.den G y a).1 hd⟩
    · obtain ⟨f, hf, h1, h2⟩ := hG.kn e he
      exact ⟨f, hf, (ht.den G _ _).1 h1, (ht.den G _ _).1 h2⟩
  · intro hG
    refine ⟨hG.edges, fun a ha o ho => by rw [ht.isHolder, ht.isPoint]; exact hG.own a ha o ho,
      fun y hy hy' => ?_, fun e he => by rw [hl]; exact hG.lic e he, fun e he => ?_⟩
    · by_cases hu : y ∈ P.unsettled
      · -- `y` was unsettled, so it is entailed by some known connection
        have hent : P.entailedB y = true := by
          by_contra hne
          apply hy'
          simp only [normalize, List.mem_filter]
          exact ⟨hu, by simpa using hne⟩
        simp only [entailedB, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hent
        obtain ⟨e, he, hye⟩ := hent
        obtain ⟨f, hf, h1, h2⟩ := hG.kn e he
        obtain ⟨l1, l2⟩ := hG.edges f hf
        rcases hye with hye | hye
        · exact ⟨f.1, l1, (ht.den G y f.1).2 (P.den_up hs hG l1 h1 hye)⟩
        · exact ⟨f.2, l2, (ht.den G y f.2).2 (P.den_up hs hG l2 h2 hye)⟩
      · obtain ⟨a, ha, hd⟩ := hG.pres y hy hu
        exact ⟨a, ha, (ht.den G y a).2 hd⟩
    · obtain ⟨f, hf, h1, h2⟩ := hG.kn e he
      exact ⟨f, hf, (ht.den G _ _).2 h1, (ht.den G _ _).2 h2⟩

theorem fieldA_sub_of {P Q : Pres} (h : SameFrame P Q) (hs : ∀ G, Q.Completes G → P.Completes G)
    (S T : List Nat) (ℓ : Nat) : Q.fieldA S T ℓ ⊆ P.fieldA S T ℓ := by
  rintro b ⟨G, hG, hb⟩
  refine ⟨G, hs G hG, ?_⟩
  have : Q.Ans G S T ℓ ↔ P.Ans G S T ℓ := by simp only [Ans, h.den]
  rw [← this]; exact hb

end Pres
end Form
