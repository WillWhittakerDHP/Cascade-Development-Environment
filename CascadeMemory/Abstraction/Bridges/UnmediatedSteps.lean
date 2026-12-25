import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Unmediated steps, bridges, and quotients

* A step `x → y` is unmediated (`AdjUnmediated`) when no third vertex lies on a route from `x` to `y` whose
  intermediate vertices avoid `x` and `y`.  Equivalently the arc is the only way from `x` to `y`: for a relation, `y` is
  unreachable once the arc is removed (`adjUnmediated_iff_not_rtg_delArc`); for a simple graph, the edge is a bridge
  (`adjUnmediated_iff_isBridge`).
* Quotients of an arbitrary relation along `f`.  If the coarse step is unmediated and the crossing is unique, the fine
  step is unmediated, whatever the blocks (`adjUnmediated_of_coarse`).  Conversely an unmediated step between different
  blocks is the unique crossing if the two endpoint blocks are strongly connected (`uniqueCrossing_of_adjUnmediated`),
  and stays unmediated in the quotient if every block that the remaining coarse steps reach from `f u` is
  (`coarse_adjUnmediated_of_adjUnmediated'`).  With all blocks strongly connected the two together are a criterion
  (`adjUnmediated_iff_coarse`).  Both directions are instances of statements about overlapping regions
  (`adjUnmediated_of_coarseO`, `coarseO_adjUnmediated_of_adjUnmediated`).
* The same for bridges of a simple graph and its simple quotient (`isBridge_iff_coarse`).  Mathlib's `IsBridge` does
  not include adjacency.
-/

namespace Cascade.Abstraction.Bridges

open Relation

universe u w
variable {V : Type u} {β : Type w}

/-! ## Definitions -/

/-- One step of `R` that lands in `S`. -/
def StepIn (R : V → V → Prop) (S : Set V) (p q : V) : Prop := R p q ∧ q ∈ S

/-- A route `a → … → b` all of whose *intermediate* vertices lie in `S`; the endpoints are free.
(`a = b` is the empty route.) -/
def RouteVia (R : V → V → Prop) (S : Set V) (a b : V) : Prop :=
  a = b ∨ ∃ c, ReflTransGen (StepIn R S) a c ∧ R c b

/-- The literal reading "every vertex after `a` lies in `S`" (including `b`). -/
def RouteViaLit (R : V → V → Prop) (S : Set V) (a b : V) : Prop :=
  ReflTransGen (StepIn R S) a b

/-- Vertices other than `x` and `y`. -/
def avoid (x y : V) : Set V := {z | z ≠ x ∧ z ≠ y}

/-- `x → y` is mediated: some third vertex `m` sits on a route `x → … → m → … → y`
whose intermediate vertices avoid `x` and `y`. -/
def Mediated (R : V → V → Prop) (x y : V) : Prop :=
  ∃ m, m ≠ x ∧ m ≠ y ∧ RouteVia R (avoid x y) x m ∧ RouteVia R (avoid x y) m y

/-- A step `x → y` between different vertices with no endpoint-avoiding intermediary. -/
def AdjUnmediated (R : V → V → Prop) (x y : V) : Prop :=
  x ≠ y ∧ R x y ∧ ¬ Mediated R x y

/-- `AdjUnmediated` with `RouteViaLit` in place of `RouteVia`.  It says only `x ≠ y ∧ R x y`
(`adjUnmediatedLit_iff`). -/
def AdjUnmediatedLit (R : V → V → Prop) (x y : V) : Prop :=
  x ≠ y ∧ R x y ∧ ¬ ∃ m, m ≠ x ∧ m ≠ y ∧
    RouteViaLit R (avoid x y) x m ∧ RouteViaLit R (avoid x y) m y

/-- The non-avoiding reading: a route through `m` may pass through `x` and `y` themselves.  On the
path 0—1—2 it makes the step 0—1 mediated by 2 (`path_not_adjUnmediatedOld`). -/
def AdjUnmediatedOld (R : V → V → Prop) (x y : V) : Prop :=
  x ≠ y ∧ R x y ∧ ¬ ∃ m, m ≠ x ∧ m ≠ y ∧ ReflTransGen R x m ∧ ReflTransGen R m y

/-- `R` with the single arc `x → y` removed. -/
def DelArc (R : V → V → Prop) (x y : V) (a b : V) : Prop := R a b ∧ ¬ (a = x ∧ b = y)

/-! ## Basic lemmas -/

theorem rtg_stepIn_eq_or_mem {R : V → V → Prop} {S : Set V} {a c : V}
    (h : ReflTransGen (StepIn R S) a c) : a = c ∨ c ∈ S := by
  rcases h.cases_tail with h | ⟨b, _, hb⟩
  · exact Or.inl h.symm
  · exact Or.inr hb.2

theorem routeVia_of_rtg {R : V → V → Prop} {S : Set V} {a b : V}
    (h : ReflTransGen (StepIn R S) a b) : RouteVia R S a b := by
  rcases h.cases_tail with h | ⟨c, hc, hcb⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨c, hc, hcb.1⟩

theorem adjUnmediatedLit_iff (R : V → V → Prop) (x y : V) :
    AdjUnmediatedLit R x y ↔ x ≠ y ∧ R x y := by
  constructor
  · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, h2, ?_⟩
    rintro ⟨m, _, hmy, _, hm⟩
    rcases rtg_stepIn_eq_or_mem hm with h | h
    · exact hmy h
    · exact h.2 rfl

theorem mediated_iff_exists {R : V → V → Prop} {x y : V} :
    Mediated R x y ↔ ∃ c, c ≠ x ∧ c ≠ y ∧
      ReflTransGen (StepIn R (avoid x y)) x c ∧ R c y := by
  constructor
  · rintro ⟨m, hmx, hmy, h1, h2⟩
    have hxm : ReflTransGen (StepIn R (avoid x y)) x m := by
      rcases h1 with h | ⟨c, hc, hcm⟩
      · exact absurd h.symm hmx
      · exact hc.tail ⟨hcm, hmx, hmy⟩
    rcases h2 with h | ⟨c, hc, hcy⟩
    · exact absurd h hmy
    · have hcS : c ∈ avoid x y := by
        rcases rtg_stepIn_eq_or_mem hc with h | h
        · exact h ▸ ⟨hmx, hmy⟩
        · exact h
      exact ⟨c, hcS.1, hcS.2, hxm.trans hc, hcy⟩
  · rintro ⟨c, hcx, hcy, hxc, hR⟩
    exact ⟨c, hcx, hcy, routeVia_of_rtg hxc, Or.inr ⟨c, .refl, hR⟩⟩

theorem mediated_iff_rtg {R r : V → V → Prop} {x y : V} (hxy : x ≠ y)
    (hsub : ∀ p q, r p q → R p q) (hxy_del : ¬ r x y)
    (hkeep : ∀ p q, R p q → q ≠ x → q ≠ y → r p q)
    (hkeep_y : ∀ c, R c y → c ≠ x → c ≠ y → r c y) :
    Mediated R x y ↔ ReflTransGen r x y := by
  rw [mediated_iff_exists]
  constructor
  · rintro ⟨c, hcx, hcy, hxc, hR⟩
    have : ReflTransGen r x c :=
      ReflTransGen.mono (fun p q h => hkeep p q h.1 h.2.1 h.2.2) _ _ hxc
    exact this.tail (hkeep_y c hR hcx hcy)
  · intro h
    by_contra hno
    have inv : ∀ z, ReflTransGen r x z →
        z = x ∨ (z ≠ x ∧ z ≠ y ∧ ReflTransGen (StepIn R (avoid x y)) x z) := by
      intro z hz
      induction hz with
      | refl => exact Or.inl rfl
      | @tail a b _ hab ih =>
        have hR := hsub a b hab
        by_cases hbx : b = x
        · exact Or.inl hbx
        by_cases hby : b = y
        · subst hby
          rcases ih with rfl | ⟨hax, hay, hxa⟩
          · exact absurd hab hxy_del
          · exact absurd ⟨a, hax, hay, hxa, hR⟩ hno
        · refine Or.inr ⟨hbx, hby, ?_⟩
          rcases ih with rfl | ⟨_, _, hxa⟩
          · exact ReflTransGen.single ⟨hR, hbx, hby⟩
          · exact hxa.tail ⟨hR, hbx, hby⟩
    rcases inv y h with h | ⟨_, h, _⟩
    · exact hxy h.symm
    · exact h rfl

/-! ## Directed characterisation -/

theorem adjUnmediated_iff_not_rtg_delArc {R : V → V → Prop} {x y : V} :
    AdjUnmediated R x y ↔ x ≠ y ∧ R x y ∧ ¬ ReflTransGen (DelArc R x y) x y := by
  have key : x ≠ y → (Mediated R x y ↔ ReflTransGen (DelArc R x y) x y) := fun hxy =>
    mediated_iff_rtg hxy (fun _ _ h => h.1) (fun h => h.2 ⟨rfl, rfl⟩)
      (fun _ _ h _ hqy => ⟨h, fun h' => hqy h'.2⟩)
      (fun _ h hcx _ => ⟨h, fun h' => hcx h'.1⟩)
  constructor
  · rintro ⟨hxy, hR, hm⟩
    exact ⟨hxy, hR, fun h => hm ((key hxy).2 h)⟩
  · rintro ⟨hxy, hR, hm⟩
    exact ⟨hxy, hR, fun h => hm ((key hxy).1 h)⟩

/-! ## Simple graphs: unmediated = bridge -/

theorem adjUnmediated_iff_isBridge (G : SimpleGraph V) (x y : V) :
    AdjUnmediated G.Adj x y ↔ G.Adj x y ∧ G.IsBridge s(x, y) := by
  have key : x ≠ y →
      (Mediated G.Adj x y ↔ ReflTransGen (G.deleteEdges {s(x, y)}).Adj x y) := fun hxy =>
    mediated_iff_rtg hxy (fun _ _ h => (SimpleGraph.deleteEdges_adj.1 h).1)
      (fun h => (SimpleGraph.deleteEdges_adj.1 h).2 rfl)
      (fun p q h hqx hqy => SimpleGraph.deleteEdges_adj.2 ⟨h, by
        simp only [Set.mem_singleton_iff, Sym2.eq_iff, not_or, not_and]
        exact ⟨fun _ h' => hqy h', fun _ h' => hqx h'⟩⟩)
      (fun c h hcx hcy => SimpleGraph.deleteEdges_adj.2 ⟨h, by
        simp only [Set.mem_singleton_iff, Sym2.eq_iff, not_or, not_and]
        exact ⟨fun h' _ => hcx h', fun h' _ => hcy h'⟩⟩)
  rw [SimpleGraph.isBridge_iff, SimpleGraph.reachable_iff_reflTransGen]
  constructor
  · rintro ⟨hxy, hA, hm⟩
    exact ⟨hA, fun h => hm ((key hxy).2 h)⟩
  · rintro ⟨hA, hb⟩
    exact ⟨hA.ne, hA, fun h => hb ((key hA.ne).1 h)⟩

/-! ## Quotients of an arbitrary relation -/

/-- Coarse relation on blocks: some arc crosses from `b` to `c`.  It does not record how many do. -/
def Coarse (R : V → V → Prop) (f : V → β) (b c : β) : Prop :=
  b ≠ c ∧ ∃ u v, f u = b ∧ f v = c ∧ R u v

/-- Every arc from block `f u` to block `f v` is `u → v`.  Only arcs in the direction of the step count: one from `f v`
back to `f u` does not matter. -/
def UniqueCrossing (R : V → V → Prop) (f : V → β) (u v : V) : Prop :=
  ∀ u' v', R u' v' → f u' = f u → f v' = f v → u' = u ∧ v' = v

/-- An arc inside block `b`. -/
def InBlock (R : V → V → Prop) (f : V → β) (b : β) (p q : V) : Prop :=
  R p q ∧ f p = b ∧ f q = b

/-- Block `b` is strongly connected internally: any two of its vertices are joined by an
`R`-route staying inside the block. For symmetric `R` this is ordinary connectivity of the
block (walks staying in the block). -/
def BlockStrong (R : V → V → Prop) (f : V → β) (b : β) : Prop :=
  ∀ p q, f p = b → f q = b → ReflTransGen (InBlock R f b) p q

/-! ### Overlapping regions

A membership relation `ρ w b` ("`w` lies in region `b`") in place of `f w = b`.  At `ρ w b := f w = b` the definitions
below are those for blocks. -/

/-- Coarse relation on regions: transport of `R` along `ρ`
(`Organization.Correspondence.transR ρ R`) off the diagonal. -/
def CoarseO (R : V → V → Prop) (ρ : V → β → Prop) (b c : β) : Prop :=
  b ≠ c ∧ ∃ p q, ρ p b ∧ ρ q c ∧ R p q

def UniqueCrossingO (R : V → V → Prop) (ρ : V → β → Prop) (A B : β) (u v : V) : Prop :=
  ∀ p q, R p q → ρ p A → ρ q B → p = u ∧ q = v

def InRegion (R : V → V → Prop) (ρ : V → β → Prop) (b : β) (p q : V) : Prop :=
  R p q ∧ ρ p b ∧ ρ q b

def RegionStrong (R : V → V → Prop) (ρ : V → β → Prop) (b : β) : Prop :=
  ∀ p q, ρ p b → ρ q b → ReflTransGen (InRegion R ρ b) p q

theorem adjUnmediated_of_coarseO {R : V → V → Prop} {ρ : V → β → Prop} {u v : V} {A B : β}
    (huv : u ≠ v) (hcov : ∀ w, ∃ b, ρ w b)
    (hQ : AdjUnmediated (CoarseO R ρ) A B) (huniq : UniqueCrossingO R ρ A B u v) :
    AdjUnmediated R u v := by
  obtain ⟨hu, hv, hR⟩ : ρ u A ∧ ρ v B ∧ R u v := by
    obtain ⟨_, p, q, hp, hq, hpq⟩ := hQ.2.1
    obtain ⟨rfl, rfl⟩ := huniq p q hpq hp hq
    exact ⟨hp, hq, hpq⟩
  rw [adjUnmediated_iff_not_rtg_delArc] at hQ ⊢
  obtain ⟨_, _, hQ⟩ := hQ
  refine ⟨huv, hR, fun h => hQ ?_⟩
  have step : ∀ w q r r', DelArc R u v w q → ρ w r → ρ q r' →
      ReflTransGen (DelArc (CoarseO R ρ) A B) A r →
      ReflTransGen (DelArc (CoarseO R ρ) A B) A r' := by
    intro w q r r' hwq hr hr' hreach
    by_cases hrr : r = r'
    · exact hrr ▸ hreach
    · refine hreach.tail ⟨⟨hrr, w, q, hr, hr', hwq.1⟩, ?_⟩
      rintro ⟨e1, e2⟩
      subst e1; subst e2
      exact hwq.2 (huniq w q hwq.1 hr hr')
  have key : ∀ w, ReflTransGen (DelArc R u v) u w →
      w = u ∨ ∀ r, ρ w r → ReflTransGen (DelArc (CoarseO R ρ) A B) A r := by
    intro w hw
    induction hw with
    | refl => exact Or.inl rfl
    | @tail a c _ hac ih =>
      right
      intro r' hr'
      rcases ih with rfl | ih
      · exact step _ _ _ _ hac hu hr' .refl
      · obtain ⟨r, hr⟩ := hcov a
        exact step _ _ _ _ hac hr hr' (ih r hr)
  rcases key v h with h' | h'
  · exact absurd h'.symm huv
  · exact h' B hv

theorem rtg_inRegion_delArc {R : V → V → Prop} {ρ : V → β → Prop} {u v : V} {A B b : β}
    (hAB : A ≠ B) (hu1 : ∀ b, ρ u b → b = A) (hv1 : ∀ b, ρ v b → b = B) {p q : V}
    (h : ReflTransGen (InRegion R ρ b) p q) : ReflTransGen (DelArc R u v) p q :=
  ReflTransGen.mono (fun a c hac => ⟨hac.1, fun ⟨ha, hc⟩ => hAB (by
    subst ha; subst hc; exact (hu1 _ hac.2.1).symm.trans (hv1 _ hac.2.2))⟩) _ _ h

theorem coarseO_adjUnmediated_of_adjUnmediated {R : V → V → Prop} {ρ : V → β → Prop}
    {u v : V} {A B : β}
    (hAB : A ≠ B) (hu : ρ u A) (hv : ρ v B)
    (hu1 : ∀ b, ρ u b → b = A) (hv1 : ∀ b, ρ v b → b = B)
    (hconn : ∀ b, ReflTransGen (DelArc (CoarseO R ρ) A B) A b → RegionStrong R ρ b)
    (h : AdjUnmediated R u v) : AdjUnmediated (CoarseO R ρ) A B := by
  rw [adjUnmediated_iff_not_rtg_delArc] at h ⊢
  obtain ⟨_, hR, h⟩ := h
  refine ⟨hAB, ⟨hAB, u, v, hu, hv, hR⟩, fun hq => h ?_⟩
  have key : ∀ b, ReflTransGen (DelArc (CoarseO R ρ) A B) A b →
      ∀ w, ρ w b → ReflTransGen (DelArc R u v) u w := by
    intro b hb
    induction hb with
    | refl =>
      intro w hw
      exact rtg_inRegion_delArc hAB hu1 hv1 (hconn _ .refl u w hu hw)
    | @tail b c hb hbc ih =>
      intro w hw
      have hc : ReflTransGen (DelArc (CoarseO R ρ) A B) A c := hb.tail hbc
      obtain ⟨⟨_, p, q, hp, hq, hpq⟩, hnot⟩ := hbc
      have h1 := ih p hp
      have h2 : DelArc R u v p q :=
        ⟨hpq, fun ⟨e1, e2⟩ => hnot ⟨by subst e1; exact hu1 _ hp, by subst e2; exact hv1 _ hq⟩⟩
      have h3 := rtg_inRegion_delArc hAB hu1 hv1 (hconn c hc q w hq hw)
      exact (h1.tail h2).trans h3
  exact key _ hq v hv

/-! ### Blocks -/

theorem rtg_inBlock_delArc {R : V → V → Prop} {f : V → β} {u v : V} {b : β}
    (hne : f u ≠ f v) {p q : V} (h : ReflTransGen (InBlock R f b) p q) :
    ReflTransGen (DelArc R u v) p q :=
  rtg_inRegion_delArc (ρ := (f · = ·)) hne (fun _ h => h.symm) (fun _ h => h.symm) h

theorem adjUnmediated_of_coarse {R : V → V → Prop} {f : V → β} {u v : V}
    (hQ : AdjUnmediated (Coarse R f) (f u) (f v)) (huniq : UniqueCrossing R f u v) :
    AdjUnmediated R u v :=
  adjUnmediated_of_coarseO (ρ := (f · = ·)) (fun h => hQ.1 (congrArg f h)) (fun w => ⟨f w, rfl⟩) hQ huniq

theorem uniqueCrossing_of_adjUnmediated {R : V → V → Prop} {f : V → β} {u v : V}
    (hne : f u ≠ f v) (hu : BlockStrong R f (f u)) (hv : BlockStrong R f (f v))
    (h : AdjUnmediated R u v) : UniqueCrossing R f u v := by
  rw [adjUnmediated_iff_not_rtg_delArc] at h
  obtain ⟨_, _, h⟩ := h
  intro u' v' hR hu' hv'
  by_contra hc
  apply h
  have h1 := rtg_inBlock_delArc (R := R) (v := v) hne (hu u u' rfl hu')
  have h3 := rtg_inBlock_delArc (R := R) (u := u) hne (hv v' v hv' rfl)
  exact (h1.tail ⟨hR, hc⟩).trans h3

theorem coarse_adjUnmediated_of_adjUnmediated' {R : V → V → Prop} {f : V → β} {u v : V}
    (hne : f u ≠ f v)
    (hconn : ∀ b, ReflTransGen (DelArc (Coarse R f) (f u) (f v)) (f u) b → BlockStrong R f b)
    (h : AdjUnmediated R u v) : AdjUnmediated (Coarse R f) (f u) (f v) :=
  coarseO_adjUnmediated_of_adjUnmediated (ρ := (f · = ·)) hne rfl rfl (fun _ h => h.symm) (fun _ h => h.symm) hconn h

theorem coarse_adjUnmediated_of_adjUnmediated {R : V → V → Prop} {f : V → β} {u v : V}
    (hne : f u ≠ f v) (hall : ∀ b, BlockStrong R f b)
    (h : AdjUnmediated R u v) : AdjUnmediated (Coarse R f) (f u) (f v) :=
  coarse_adjUnmediated_of_adjUnmediated' hne (fun b _ => hall b) h

theorem adjUnmediated_iff_coarse {R : V → V → Prop} {f : V → β} {u v : V}
    (hne : f u ≠ f v) (hall : ∀ b, BlockStrong R f b) :
    AdjUnmediated R u v ↔
      AdjUnmediated (Coarse R f) (f u) (f v) ∧ UniqueCrossing R f u v :=
  ⟨fun h => ⟨coarse_adjUnmediated_of_adjUnmediated hne hall h,
      uniqueCrossing_of_adjUnmediated hne (hall _) (hall _) h⟩,
    fun ⟨h1, h2⟩ => adjUnmediated_of_coarse h1 h2⟩

/-! ## Simple-graph quotient, as the symmetric instance -/

/-- The simple coarse graph `H`: `H.Adj b c ↔ b ≠ c ∧ ∃ u v, f u = b ∧ f v = c ∧ G.Adj u v`. -/
def coarseGraph (G : SimpleGraph V) (f : V → β) : SimpleGraph β where
  Adj := Coarse G.Adj f
  symm := ⟨fun _ _ ⟨h, u, v, hu, hv, huv⟩ => ⟨h.symm, v, u, hv, hu, huv.symm⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

theorem coarseGraph_adj (G : SimpleGraph V) (f : V → β) (b c : β) :
    (coarseGraph G f).Adj b c ↔ b ≠ c ∧ ∃ u v, f u = b ∧ f v = c ∧ G.Adj u v := Iff.rfl

theorem isBridge_of_coarse_isBridge {G : SimpleGraph V} {f : V → β} {u v : V}
    (hH : (coarseGraph G f).IsBridge s(f u, f v))
    (huniq : UniqueCrossing G.Adj f u v) : G.IsBridge s(u, v) := by
  by_cases hA : G.Adj u v
  · have hne : f u ≠ f v := by
      intro h
      rw [SimpleGraph.isBridge_iff, h] at hH
      exact hH (SimpleGraph.Reachable.refl _)
    have hHA : (coarseGraph G f).Adj (f u) (f v) := ⟨hne, u, v, rfl, rfl, hA⟩
    have hQ := (adjUnmediated_iff_isBridge (coarseGraph G f) (f u) (f v)).2 ⟨hHA, hH⟩
    exact ((adjUnmediated_iff_isBridge G u v).1 (adjUnmediated_of_coarse hQ huniq)).2
  · rw [SimpleGraph.isBridge_iff, SimpleGraph.reachable_iff_reflTransGen] at hH ⊢
    intro hr
    apply hH
    have hr' : ReflTransGen G.Adj u v :=
      ReflTransGen.mono (fun a b h => (SimpleGraph.deleteEdges_adj.1 h).1) _ _ hr
    have key : ∀ w, ReflTransGen G.Adj u w →
        ReflTransGen ((coarseGraph G f).deleteEdges {s(f u, f v)}).Adj (f u) (f w) := by
      intro w hw
      induction hw with
      | refl => exact .refl
      | @tail a c _ hac ih =>
        by_cases hfa : f a = f c
        · rw [← hfa]; exact ih
        · refine ih.tail (SimpleGraph.deleteEdges_adj.2 ⟨⟨hfa, a, c, rfl, rfl, hac⟩, ?_⟩)
          intro hm
          rw [Set.mem_singleton_iff, Sym2.eq_iff] at hm
          rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · obtain ⟨e1, e2⟩ := huniq a c hac h1 h2
            exact hA (e1 ▸ e2 ▸ hac)
          · obtain ⟨e1, e2⟩ := huniq c a hac.symm h2 h1
            exact hA (e1 ▸ e2 ▸ hac.symm)
    exact key v hr'

theorem uniqueCrossing_of_isBridge {G : SimpleGraph V} {f : V → β} {u v : V}
    (hA : G.Adj u v) (hne : f u ≠ f v)
    (hu : BlockStrong G.Adj f (f u)) (hv : BlockStrong G.Adj f (f v))
    (hb : G.IsBridge s(u, v)) : UniqueCrossing G.Adj f u v :=
  uniqueCrossing_of_adjUnmediated hne hu hv ((adjUnmediated_iff_isBridge G u v).2 ⟨hA, hb⟩)

theorem coarse_isBridge_of_isBridge' {G : SimpleGraph V} {f : V → β} {u v : V}
    (hA : G.Adj u v) (hne : f u ≠ f v)
    (hconn : ∀ b, ReflTransGen (DelArc (coarseGraph G f).Adj (f u) (f v)) (f u) b →
      BlockStrong G.Adj f b)
    (hb : G.IsBridge s(u, v)) : (coarseGraph G f).IsBridge s(f u, f v) :=
  ((adjUnmediated_iff_isBridge _ _ _).1 (coarse_adjUnmediated_of_adjUnmediated' hne hconn
    ((adjUnmediated_iff_isBridge G u v).2 ⟨hA, hb⟩))).2

theorem coarse_isBridge_of_isBridge {G : SimpleGraph V} {f : V → β} {u v : V}
    (hA : G.Adj u v) (hne : f u ≠ f v) (hall : ∀ b, BlockStrong G.Adj f b)
    (hb : G.IsBridge s(u, v)) : (coarseGraph G f).IsBridge s(f u, f v) :=
  coarse_isBridge_of_isBridge' hA hne (fun b _ => hall b) hb

theorem isBridge_iff_coarse {G : SimpleGraph V} {f : V → β} {u v : V}
    (hA : G.Adj u v) (hne : f u ≠ f v) (hall : ∀ b, BlockStrong G.Adj f b) :
    G.IsBridge s(u, v) ↔
      (coarseGraph G f).IsBridge s(f u, f v) ∧ UniqueCrossing G.Adj f u v :=
  ⟨fun hb => ⟨coarse_isBridge_of_isBridge hA hne hall hb,
      uniqueCrossing_of_isBridge hA hne (hall _) (hall _) hb⟩,
    fun ⟨h1, h2⟩ => isBridge_of_coarse_isBridge h1 h2⟩

theorem blockStrong_iff_induce (G : SimpleGraph V) (f : V → β) (b : β) :
    BlockStrong G.Adj f b ↔
      ∀ p q : {z // f z = b}, (G.induce {z | f z = b}).Reachable p q := by
  constructor
  · intro h p q
    rw [SimpleGraph.reachable_iff_reflTransGen]
    have : ∀ y, ReflTransGen (InBlock G.Adj f b) p.1 y → ∀ hy : f y = b,
        ReflTransGen (G.induce {z | f z = b}).Adj p ⟨y, hy⟩ := by
      intro y hy
      induction hy with
      | refl => intro _; exact .refl
      | @tail a c _ hac ih =>
        intro _
        exact (ih hac.2.1).tail (by simpa using hac.1)
    exact this q.1 (h p.1 q.1 p.2 q.2) q.2
  · intro h p q hp hq
    have hr := (SimpleGraph.reachable_iff_reflTransGen _ _).1 (h ⟨p, hp⟩ ⟨q, hq⟩)
    exact ReflTransGen.lift (p := InBlock G.Adj f b) (fun z : {z // f z = b} => z.1)
      (fun a c hac => (⟨by simpa using hac, a.2, c.2⟩ : InBlock G.Adj f b a.1 c.1)) _ _ hr

end Cascade.Abstraction.Bridges
