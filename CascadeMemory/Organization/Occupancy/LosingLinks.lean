import CascadeMemory.Inquiry.DisturbingTests.PresentQuestions
import CascadeMemory.Organization.Supplier.Modes
import CascadeMemory.Reorganization.Refinement.Subhierarchy
import Mathlib.Logic.Encodable.Basic
import Organization.Supplier

/-!
# Testing an unknown organization under demands that lose links for good

An organization has links in effect in each of several states, more of them in a higher state (`Links`, `family`).  A
test puts it in a state, reads there one structural relation at the bearer where a thing is, and may move the thing.
It may also be a test in which every link not in effect in that state is lost for good: then in every state only links
that were in effect in the state of the test remain.  The family is every well-formed organization with such links.

* **What lasts never needs choice** (`lasting_fixed_iff`).  For finitely many tests and a thing that stays among
  finitely many bearers, on any part of the family that the tests do not leave, a downward-closed issue is settled
  lastingly by some strategy exactly when by some fixed list.  The family is infinite, and the readings of a list depend
  on finitely many facts about an organization.  Tests that alter organizations in other ways can depend on infinitely
  many, and then three tests at one bearer can need choice for a question that they preserve
  (`Pending.altering_adaptive_not_fixed`).
* **What was the case at first may need it** (`original_fixed_iff`).  If any two states have a common upper one, then
  fixed lists settle every question about the original links that strategies do, for all finite sets of losing tests,
  exactly when any two states are comparable.  With comparable states one goes from the highest state down.
* **Two states that cannot be compared** (`losing_realizes_mode`).  Under a common upper state there are four organizations
  told apart by a mode, which the upper state always shows, and a bit.  Of the two states only the one that the mode
  names shows the bit, and only until the other has been tested.
* **What knowledge costs.**  A strategy that settles whether a thing reaches a whole in state `j` puts every
  organization where it does, unless by being its constituent, in some state at or below `j` (`imposes_of_original`).
  One that settles it lastingly puts every organization that would still reach after the losing test `e` in some state
  at or below that of `e` (`imposes_of_lasting`).  Doing every test and then reading suffices
  (`lasting_of_all`).

The two lower bounds use no description of which organizations there are: the organization that defeats a strategy is
the given one with its links out of effect in the states at or below the one that was avoided (`cut`).
-/

set_option autoImplicit false

namespace Cascade.Organization.Occupancy.LosingLinks

open Reference FinHigraph Inquiry.DisturbingTests.AdaptivePlans
open _root_.Inquiry.Resolution (Issue partIssue)

variable {I ε : Type}

open Classical in
/-- What an organization says when the links `S`, and no others, are in effect. -/
noncomputable abbrev inEffect (O : Org) (S : Set (Fin O.n × Fin O.n)) : Atoms :=
  (Organization.Supplier.Modes.inMode O (Finset.univ.filter (· ∈ S)).toList).atoms

/-- An organization and the links in effect in each state.  Its own edges are not read. -/
structure Links (I : Type) where
  org : Org
  on : I → Set (Fin org.n × Fin org.n)

/-- The tests: `st e` is the state imposed, `key e` the relation read, `move e` where the thing goes after the reading,
and `loses e` says that links not in effect in that state are lost. -/
noncomputable def probing (st : ε → I) (key : ε → Key) (move : ε → Prop → ℕ → ℕ) (loses : ε → Prop) :
    Model (Links I × ℕ) ε Prop where
  read e x := (inEffect x.1.org (x.1.on (st e))).holds (key e) x.2
  effect e x := (⟨x.1.org, fun i => x.1.on i ∩ {a | loses e → a ∈ x.1.on (st e)}⟩,
    move e ((inEffect x.1.org (x.1.on (st e))).holds (key e) x.2) x.2)

/-- Every well-formed organization with links that a higher state keeps in effect, the thing being at a bearer in `B`. -/
def family (I : Type) [Preorder I] (B : Set ℕ) : Set (Links I × ℕ) :=
  {x | x.1.org.wellFormed = true ∧ Monotone x.1.on ∧ x.2 ∈ B}

theorem reaches_none {O : Org} {X ℓ b : ℕ} :
    (inEffect O ∅).holds (.reaches X ℓ) b ↔ O.atoms.constituent X b := by
  classical
  constructor
  · rintro ⟨h, y, a, h1, h2, h3, k, -, w⟩
    cases w with
    | nil => exact ⟨h, y, h3, h1, h2⟩
    | snoc _ he => exact absurd (Finset.mem_filter.1 (Finset.mem_toList.1 he)).2 (Set.notMem_empty _)
  · rintro ⟨h, y, h3, h1, h2⟩
    exact ⟨h, y, _, h1, h2, h3, 0, Nat.zero_le _, .nil _⟩

section general
variable [Preorder I] {st : ε → I} {key : ε → Key} {move : ε → Prop → ℕ → ℕ} {loses : ε → Prop} {B : Set ℕ}

theorem effect_mem (hcl : ∀ e r, ∀ b ∈ B, move e r b ∈ B) (e : ε) :
    ∀ x ∈ family I B, (probing st key move loses).effect e x ∈ family I B :=
  fun _ hx => ⟨hx.1, fun _ _ h => Set.inter_subset_inter_left _ (hx.2.1 h), hcl _ _ _ hx.2.2⟩

theorem finite_runs [Finite ε] (hB : B.Finite) (hcl : ∀ e r, ∀ b ∈ B, move e r b ∈ B) :
    ((fun x (w : List ε) => (probing st key move loses).run (preset w) x) '' family I B).Finite := by
  have := hB.to_subtype
  let π (x : Links I × ℕ) : ℕ × (Set ε → ε → B → Prop) := (x.2, fun S e c =>
    (inEffect x.1.org (x.1.on (st e) ∩ {a | ∀ e' ∈ S, loses e' → a ∈ x.1.on (st e')})).holds (key e) c)
  refine Model.finite_records (π := π) ?_ ?_
  · refine (hB.prod (Set.finite_univ (α := Set ε → ε → B → Prop))).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hx.2.2, trivial⟩
  intro x hx y hy h w
  induction w generalizing x y with
  | nil => rfl
  | cons e w ih =>
    have hb : x.2 = y.2 := congrArg Prod.fst h
    have ht : (π x).2 = (π y).2 := congrArg Prod.snd h
    have hr : (probing st key move loses).read e x = (probing st key move loses).read e y := by
      have := congrFun (congrFun (congrFun ht ∅) e) ⟨x.2, hx.2.2⟩
      simp only [π, Set.mem_empty_iff_false, false_implies, implies_true, Set.ofPred_true, Set.inter_univ] at this
      change _ = (inEffect y.1.org (y.1.on (st e))).holds (key e) y.2
      rw [← hb]
      exact this
    have tab (z : Links I × ℕ) (S : Set ε) (e' : ε) (c : B) :
        (π ((probing st key move loses).effect e z)).2 S e' c = (π z).2 (insert e S) e' c := by
      change (inEffect z.1.org _).holds _ _ = (inEffect z.1.org _).holds _ _
      congr 2
      ext a
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.forall_mem_insert]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h1, h2, fun e'' he hl => (h3 e'' he hl).1⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨h1, h2⟩, fun e'' he hl => ⟨h3 e'' he hl, h2⟩⟩
    have next := ih _ (effect_mem (st := st) (key := key) (loses := loses) hcl e x hx) _
      (effect_mem (st := st) (key := key) (loses := loses) hcl e y hy) (by
        refine Prod.ext ?_ (funext fun S => funext fun e' => funext fun c => ?_)
        · change move e ((probing st key move loses).read e x) x.2 = move e ((probing st key move loses).read e y) y.2
          rw [hr, hb]
        · rw [tab, tab, ht])
    simp only [preset, Model.run, hr, next]

theorem lasting_fixed_iff [Finite ε] (hB : B.Finite) (hcl : ∀ e r, ∀ b ∈ B, move e r b ∈ B)
    {F : Set (Links I × ℕ)} (hF : F ⊆ family I B) (hF' : ∀ e, ∀ x ∈ F, (probing st key move loses).effect e x ∈ F)
    {J : Issue (Links I × ℕ)} (hJ : ∀ s t : Set (Links I × ℕ), t ⊆ s → s ∈ J → t ∈ J) :
    (∃ t, (probing st key move loses).SettlesPresent F (lasting (probing st key move loses).effect J) t) ↔
      ∃ w : List ε, (probing st key move loses).SettlesPresent F (lasting (probing st key move loses).effect J)
        (preset w) := by
  have h := Model.settlesPresent_tfae_of_finite_records
    ((finite_runs (st := st) (key := key) (loses := loses) hB hcl).subset (Set.image_mono hF))
    hF' (lasting_down hJ) preserved_lasting
  exact h _ (.tail _ (.head _)) _ (.tail _ (.tail _ (.head _)))

/-! ### What a strategy must impose -/

/-- The same organization, with its links out of effect in the states at or below `m`. -/
def cut (m : I) (x : Links I × ℕ) : Links I × ℕ := (⟨x.1.org, fun i => {a | a ∈ x.1.on i ∧ ¬ i ≤ m}⟩, x.2)

theorem cut_mem {m : I} {x : Links I × ℕ} (hx : x ∈ family I B) : cut m x ∈ family I B :=
  ⟨hx.1, fun _ _ h _ ha => ⟨hx.2.1 h ha.1, fun h' => ha.2 (h.trans h')⟩, hx.2.2⟩

theorem cut_on_of_le {m i : I} {x : Links I × ℕ} (h : i ≤ m) : (cut m x).1.on i = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun _ ha => ha.2 h

theorem step_cut {m : I} {e : ε} (h : ¬ st e ≤ m) (x : Links I × ℕ) :
    (probing st key move loses).read e (cut m x) = (probing st key move loses).read e x ∧
      (probing st key move loses).effect e (cut m x) = cut m ((probing st key move loses).effect e x) := by
  have hon : (cut m x).1.on (st e) = x.1.on (st e) := Set.ext fun a => and_iff_left h
  have hr : (probing st key move loses).read e (cut m x) = (probing st key move loses).read e x := by
    change (inEffect x.1.org ((cut m x).1.on (st e))).holds _ _ = _
    rw [hon]
    rfl
  refine ⟨hr, Prod.ext ?_ (congrArg (move e · x.2) hr)⟩
  change (⟨x.1.org, _⟩ : Links I) = ⟨x.1.org, _⟩
  congr 1
  funext i
  ext a
  change (a ∈ (cut m x).1.on i ∧ (loses e → a ∈ (cut m x).1.on (st e))) ↔ _
  rw [hon]
  change (a ∈ x.1.on i ∧ ¬ i ≤ m) ∧ _ ↔ (a ∈ x.1.on i ∧ (loses e → a ∈ x.1.on (st e))) ∧ ¬ i ≤ m
  tauto

theorem run_cut {m : I} {t : Tree ε Prop} {x : Links I × ℕ}
    (h : ∀ e ∈ (probing st key move loses).asks t x, ¬ st e ≤ m) :
    (probing st key move loses).run t (cut m x) = (probing st key move loses).run t x ∧
      (probing st key move loses).asks t (cut m x) = (probing st key move loses).asks t x ∧
        (probing st key move loses).final ((probing st key move loses).asks t x) (cut m x) =
          cut m ((probing st key move loses).final ((probing st key move loses).asks t x) x) := by
  induction t generalizing x with
  | done => exact ⟨rfl, rfl, rfl⟩
  | ask e k ih =>
    simp only [Model.asks, List.forall_mem_cons] at h
    obtain ⟨hr, he⟩ := step_cut (st := st) (key := key) (move := move) (loses := loses) h.1 x
    obtain ⟨h1, h2, h3⟩ := ih _ h.2
    refine ⟨by simp only [Model.run, hr, he, h1], by simp only [Model.asks, hr, he, h2], ?_⟩
    simp only [Model.asks, Model.final_cons, he, h3]

theorem imposes_of_original {t : Tree ε Prop} {j : I} {X ℓ b : ℕ}
    (ht : separates (disagreements (· ∈ family I B) fun x => (inEffect x.1.org (x.1.on j)).holds (.reaches X ℓ) b)
      ((probing st key move loses).run t))
    {x : Links I × ℕ} (hx : x ∈ family I B) (hc : ¬ x.1.org.atoms.constituent X b)
    (hr : (inEffect x.1.org (x.1.on j)).holds (.reaches X ℓ) b) :
    ∃ e ∈ (probing st key move loses).asks t x, st e ≤ j := by
  by_contra hn
  push Not at hn
  refine ht x (cut j x) ⟨hx, cut_mem hx, fun he => ?_⟩ (run_cut hn).1.symm
  have he : (inEffect x.1.org ((cut j x).1.on j)).holds (.reaches X ℓ) b := (iff_of_eq he).1 hr
  rw [cut_on_of_le le_rfl] at he
  exact hc (reaches_none.1 he)

theorem imposes_of_lasting {t : Tree ε Prop} {j : I} {X ℓ b : ℕ}
    (ht : (probing st key move loses).SettlesPresent (family I B) (lasting (probing st key move loses).effect
      (partIssue fun x => (inEffect x.1.org (x.1.on j)).holds (.reaches X ℓ) b)) t)
    {x : Links I × ℕ} (hx : x ∈ family I B) (hc : ¬ x.1.org.atoms.constituent X b) {e : ε} (he : loses e)
    (hr : let y := (probing st key move loses).final ((probing st key move loses).asks t x ++ [e]) x
      (inEffect y.1.org (y.1.on j)).holds (.reaches X ℓ) b) :
    ∃ e' ∈ (probing st key move loses).asks t x, st e' ≤ st e := by
  by_contra hn
  push Not at hn
  obtain ⟨h1, h2, h3⟩ := run_cut hn
  rw [lasting_partIssue, Model.settlesPresent_partIssue_iff] at ht
  have same := congrFun (ht x hx (cut (st e) x) (cut_mem hx) h1.symm) [e]
  rw [h2, h3] at same
  rw [Model.final_append] at hr
  have hr' := (iff_of_eq same).1 hr
  have org (w : List ε) (z : Links I × ℕ) (c : ℕ) :
      ((probing st key move loses).final w z).1.org.atoms.constituent X c ↔ z.1.org.atoms.constituent X c := by
    induction w generalizing z with
    | nil => rfl
    | cons e w ih => exact (ih _).trans Iff.rfl
  generalize hz : (probing st key move loses).final ((probing st key move loses).asks t x) x = z at hr'
  have hoff : ((probing st key move loses).effect e (cut (st e) z)).1.on j = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun a ha => (ha.2 he).2 le_rfl
  change (inEffect z.1.org (((probing st key move loses).effect e (cut (st e) z)).1.on j)).holds (.reaches X ℓ) b at hr'
  rw [hoff] at hr'
  exact hc ((org _ x b).1 (hz ▸ reaches_none.1 hr'))

end general

/-! ### Tests that all lose links, made where the thing stays -/

section staying
variable {st : ε → I} {key : ε → Key}

/-- The tests in which the thing stays where it is and every link not in effect is lost. -/
noncomputable abbrev losing (st : ε → I) (key : ε → Key) : Model (Links I × ℕ) ε Prop :=
  probing st key (fun _ _ b => b) fun _ => True

theorem final_losing (w : List ε) (x : Links I × ℕ) : (losing st key).final w x =
    (⟨x.1.org, fun i => {a | a ∈ x.1.on i ∧ ∀ e ∈ w, a ∈ x.1.on (st e)}⟩, x.2) := by
  induction w generalizing x with
  | nil => simp [Model.final_nil]
  | cons e w ih =>
    rw [Model.final_cons, ih]
    refine Prod.ext ?_ rfl
    change (⟨x.1.org, _⟩ : Links I) = ⟨x.1.org, _⟩
    congr 1
    funext i
    ext a
    simp only [Set.mem_ofPred_eq, List.forall_mem_cons]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, h2 trivial, fun e he => (h3 e he).1⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, fun _ => h2⟩, fun e he => ⟨h3 e he, fun _ => h2⟩⟩

theorem read_losing (p : List ε) (e : ε) (x : Links I × ℕ) : (losing st key).read e ((losing st key).final p x) =
    (inEffect x.1.org {a | a ∈ x.1.on (st e) ∧ ∀ e' ∈ p, a ∈ x.1.on (st e')}).holds (key e) x.2 := by
  rw [final_losing]
  rfl

theorem lasting_of_all [Preorder I] {w : List ε} (hw : ∀ e, e ∈ w) {X ℓ b : ℕ} {e₀ : ε} (h₀ : key e₀ = .reaches X ℓ) :
    (losing st key).SettlesPresent (family I {b}) (lasting (losing st key).effect
      (partIssue fun x => (inEffect x.1.org (x.1.on (st e₀))).holds (.reaches X ℓ) b)) (preset (w ++ [e₀])) := by
  rw [lasting_partIssue, Model.settlesPresent_partIssue_iff]
  intro x hx x' hx' h
  funext u
  have hr := ((losing st key).run_preset_eq_iff _ x x').1 h w e₀ List.prefix_rfl
  rw [read_losing, read_losing, h₀, hx.2.2, hx'.2.2] at hr
  let F (z : Links I × ℕ) : Prop := (inEffect z.1.org (z.1.on (st e₀))).holds (.reaches X ℓ) b
  have val (z : Links I × ℕ) : F (after (losing st key).effect u
      ((losing st key).final ((losing st key).asks (preset (w ++ [e₀])) z) z)) =
        (inEffect z.1.org {a | a ∈ z.1.on (st e₀) ∧ ∀ e' ∈ w, a ∈ z.1.on (st e')}).holds (.reaches X ℓ) b := by
    rw [Model.asks_preset]
    change F ((losing st key).final u ((losing st key).final (w ++ [e₀]) z)) = _
    rw [← Model.final_append, final_losing]
    change (inEffect z.1.org _).holds _ _ = _
    congr 2
    ext a
    exact and_congr_right fun _ => ⟨fun h e _ => h e (by simp [hw e]), fun h e _ => h e (hw e)⟩
  exact (val x).trans (hr.trans (val x').symm)

variable [Preorder I]

private theorem exists_lowest (h : ∀ e e' : ε, st e ≤ st e' ∨ st e' ≤ st e) :
    ∀ l : List ε, l ≠ [] → ∃ m ∈ l, ∀ e ∈ l, st m ≤ st e
  | [], h' => (h' rfl).elim
  | [a], _ => ⟨a, by simp, by simp⟩
  | a :: b :: l, _ => by
    obtain ⟨m, hm, hl⟩ := exists_lowest h (b :: l) (by simp)
    rcases h a m with h' | h'
    · exact ⟨a, by simp, List.forall_mem_cons.2 ⟨le_rfl, fun e he => h'.trans (hl e he)⟩⟩
    · exact ⟨m, List.mem_cons_of_mem _ hm, List.forall_mem_cons.2 ⟨h', hl⟩⟩

private theorem exists_descending (h : ∀ e e' : ε, st e ≤ st e' ∨ st e' ≤ st e) (l : List ε) :
    ∃ l' : List ε, (∀ e, e ∈ l' ↔ e ∈ l) ∧ l'.Pairwise fun a c => st c ≤ st a := by
  classical
  induction l with
  | nil => exact ⟨[], fun _ => Iff.rfl, .nil⟩
  | cons a l ih =>
    obtain ⟨l', hm, hp⟩ := ih
    refine ⟨l'.filter (fun e => st a ≤ st e) ++ a :: l'.filter (fun e => ¬ st a ≤ st e), fun e => ?_, ?_⟩
    · by_cases he : st a ≤ st e <;> simp [he, hm, or_comm]
    · rw [List.pairwise_append, List.pairwise_cons]
      refine ⟨hp.sublist List.filter_sublist, ⟨fun c hc => ?_, hp.sublist List.filter_sublist⟩, fun c hc d hd => ?_⟩
      · exact (h a c).resolve_left (by simpa using (List.mem_filter.1 hc).2)
      · have hc : st a ≤ st c := by simpa using (List.mem_filter.1 hc).2
        rcases List.mem_cons.1 hd with rfl | hd
        · exact hc
        · exact ((h a d).resolve_left (by simpa using (List.mem_filter.1 hd).2)).trans hc

theorem exists_greatest_of_comparable [Finite ε] (h : ∀ e e' : ε, st e ≤ st e' ∨ st e' ≤ st e) (b : ℕ) :
    ∃ w : List ε, ∀ t, (losing st key).Refines (· ∈ family I {b}) (preset w) t := by
  classical
  cases nonempty_fintype ε
  obtain ⟨l, hl, hp⟩ := exists_descending h Finset.univ.toList
  have hl (e : ε) : e ∈ l := (hl e).2 (by simp)
  have low (p : List ε) (e m : ε) (hm : m ∈ p ++ [e]) (hle : ∀ e' ∈ p ++ [e], st m ≤ st e') {x : Links I × ℕ}
      (hx : x ∈ family I {b}) : (losing st key).read e ((losing st key).final p x) =
        (inEffect x.1.org (x.1.on (st m))).holds (key e) b := by
    rw [read_losing, hx.2.2]
    congr 2
    ext a
    constructor
    · rintro ⟨h1, h2⟩
      rcases List.mem_append.1 hm with hm | hm
      · exact h2 m hm
      · rwa [List.mem_singleton.1 hm]
    · exact fun ha => ⟨hx.2.1 (hle e (by simp)) ha, fun e' he' => hx.2.1 (hle e' (by simp [he'])) ha⟩
  let block (m : ε) : List ε := m :: l.filter fun e => st m ≤ st e
  refine ⟨l.flatMap block, fun t x y hx hy hxy => ?_⟩
  have table (m e : ε) (hme : st m ≤ st e) : (inEffect x.1.org (x.1.on (st m))).holds (key e) b =
      (inEffect y.1.org (y.1.on (st m))).holds (key e) b := by
    obtain ⟨l₁, l₂, h₁⟩ := List.append_of_mem (hl m)
    obtain ⟨f₁, f₂, h₂⟩ := List.append_of_mem (List.mem_filter.2 ⟨hl e, decide_eq_true hme⟩ :
      e ∈ l.filter fun e => st m ≤ st e)
    have hpre : (l₁.flatMap block ++ m :: f₁) ++ [e] <+: l.flatMap block :=
      ⟨f₂ ++ l₂.flatMap block, by
        conv_rhs => rw [h₁, List.flatMap_append, List.flatMap_cons]
        simp only [block, h₂, List.append_assoc, List.cons_append, List.nil_append]⟩
    have hle : ∀ e' ∈ (l₁.flatMap block ++ m :: f₁) ++ [e], st m ≤ st e' := by
      intro e' he'
      simp only [List.mem_append, List.mem_cons, List.mem_flatMap, List.not_mem_nil, or_false] at he'
      rcases he' with (⟨m', hm', he'⟩ | rfl | he') | rfl
      · have hmm : st m ≤ st m' := by
          rw [h₁, List.pairwise_append] at hp
          exact hp.2.2 m' hm' m (by simp)
        rcases List.mem_cons.1 he' with rfl | he'
        · exact hmm
        · exact hmm.trans (by simpa using (List.mem_filter.1 he').2)
      · exact le_rfl
      · have : e' ∈ l.filter fun e => st m ≤ st e := by rw [h₂]; simp [he']
        simpa using (List.mem_filter.1 this).2
      · exact hme
    have hm : m ∈ (l₁.flatMap block ++ m :: f₁) ++ [e] := by simp
    rw [← low _ e m hm hle hx, ← low _ e m hm hle hy]
    exact ((losing st key).run_preset_eq_iff _ x y).1 hxy _ e hpre
  have all (v : List ε) : (losing st key).run (preset v) x = (losing st key).run (preset v) y := by
    refine ((losing st key).run_preset_eq_iff _ x y).2 fun p e _ => ?_
    obtain ⟨m, hm, hle⟩ := exists_lowest h (p ++ [e]) (by simp)
    rw [low p e m hm hle hx, low p e m hm hle hy]
    exact table m e (hle e (by simp))
  exact ((losing st key).run_eq_of_run_asks (all _).symm).symm

end staying

/-! ### Two states that cannot be compared -/

/-- The bearer `0` stands alone in blob `2`, which whole `0` contains if `c`; no blob contains anything else. -/
def small (c : Bool) : Org :=
  ⟨3, ⟨fun x => if x = 0 ∧ c = true then [2] else [], fun _ _ => 0, []⟩, fun x => if x = 2 then [0] else []⟩

theorem small_constituent (c : Bool) (S : Set (Fin 3 × Fin 3)) :
    (inEffect (small c) S).holds (.constituent 0) 0 ↔ c = true := by
  constructor
  · rintro ⟨h, a, ha, -, hb⟩
    obtain rfl | ⟨d, hd, -⟩ := Relation.ReflTransGen.cases_head ha
    · exact absurd hb (show ¬ (0 : ℕ) ∈ ([] : List ℕ) by simp)
    · by_contra hc
      change d ∈ (if (0 : Fin 3) = 0 ∧ c = true then [(2 : Fin 3)] else []) at hd
      rw [ite_eq_right fun h => hc h.2] at hd
      cases hd
  · rintro rfl
    exact ⟨show 0 < 3 by decide, (2 : Fin 3), .single (show (2 : Fin 3) ∈ [(2 : Fin 3)] by simp), rfl,
      show 0 ∈ [0] by simp⟩

theorem small_reaches (c : Bool) {S : Set (Fin 3 × Fin 3)} (h : (2, 1) ∈ S) :
    (inEffect (small c) S).holds (.reaches 1 1) 0 := by
  classical
  refine ⟨show 1 < 3 by decide, (2 : Fin 3), (2 : Fin 3), rfl, show 0 ∈ [0] by simp, .refl, 1, le_rfl,
    .snoc (.nil _) ?_⟩
  change ((2, 1) : Fin 3 × Fin 3) ∈ (Finset.univ.filter (· ∈ S)).toList
  exact Finset.mem_toList.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)

theorem small_not_reaches (c : Bool) : ¬ (inEffect (small c) ∅).holds (.reaches 1 1) 0 := by
  rw [reaches_none]
  rintro ⟨h, a, ha, -, hb⟩
  obtain rfl | ⟨d, hd, -⟩ := Relation.ReflTransGen.cases_head ha
  · exact absurd hb (show ¬ (0 : ℕ) ∈ ([] : List ℕ) by simp)
  · change d ∈ (if (1 : Fin 3) = 0 ∧ c = true then [(2 : Fin 3)] else []) at hd
    rw [ite_eq_right fun h => absurd h.1 (by decide)] at hd
    cases hd

theorem losing_realizes_mode [Preorder I] {u : I} (two : Bool → I) (hu : ∀ g, two g ≤ u)
    (hne : ∀ g, ¬ two (!g) ≤ two g) : ∃ (key : Option Bool → Key) (x : Bool → Bool → Links I × ℕ),
      let M := losing (fun e => e.elim u two) key
      (∀ m v, x m v ∈ family I {0}) ∧ ∀ (w : List (Option Bool)) (m v : Bool),
        (M.read none (M.final w (x m v)) ↔ m = true) ∧
          ∀ g, M.read (some g) (M.final w (x m v)) ↔ g = m ∧ v = true ∧ some (!g) ∉ w := by
  refine ⟨fun e => e.elim (.constituent 0) fun _ => .reaches 1 1,
    fun m v => (⟨small m, fun k => {a | a = ((2 : Fin 3), (1 : Fin 3)) ∧ v = true ∧ two m ≤ k}⟩, 0),
    fun m v => ⟨show (small m).wellFormed = true by cases m <;> decide +kernel,
      fun _ _ h _ ha => ⟨ha.1, ha.2.1, ha.2.2.trans h⟩, rfl⟩, fun w m v => ⟨?_, fun g => ?_⟩⟩
  · rw [read_losing]
    exact small_constituent _ _
  rw [read_losing]
  let on (k : I) : Set (Fin 3 × Fin 3) := {a | a = ((2 : Fin 3), (1 : Fin 3)) ∧ v = true ∧ two m ≤ k}
  change (inEffect (small m) {a | a ∈ on (two g) ∧ ∀ e ∈ w, a ∈ on (e.elim u two)}).holds (.reaches 1 1) 0 ↔ _
  have other {g : Bool} (hg : two m ≤ two g) : g = m := by
    by_contra h
    exact hne g (by rwa [← Bool.eq_not.2 (Ne.symm h)])
  constructor
  · intro h
    by_contra hn
    refine small_not_reaches m ?_
    convert h using 2
    refine (Set.eq_empty_iff_forall_notMem.2 fun a ha => hn ?_).symm
    obtain rfl := other ha.1.2.2
    exact ⟨rfl, ha.1.2.1, fun hw => hne (!g) (by rw [Bool.not_not]; exact (ha.2 _ hw).2.2)⟩
  · rintro ⟨rfl, hv, hw⟩
    refine small_reaches g ⟨⟨rfl, hv, le_rfl⟩, fun e he => ⟨rfl, hv, ?_⟩⟩
    cases e with
    | none => exact hu g
    | some b =>
      obtain rfl : b = g := by
        by_contra hb
        exact hw (by rwa [← Bool.eq_not.2 hb])
      exact le_rfl

theorem original_fixed_iff [Preorder I] (hI : ∀ i j : I, ∃ u, i ≤ u ∧ j ≤ u) :
    (∀ (ε : Type) [Finite ε] (st : ε → I) (key : ε → Key) (b : ℕ) (A : Type) (q : Links I → A),
      (losing st key).adaptive (disagreements (· ∈ family I {b}) (q ∘ Prod.fst)) →
        (losing st key).fixed (disagreements (· ∈ family I {b}) (q ∘ Prod.fst))) ↔
      ∀ i j : I, i ≤ j ∨ j ≤ i := by
  classical
  constructor
  swap
  · rintro h ε _ st key b A q ⟨t, ht⟩
    obtain ⟨w, hw⟩ := exists_greatest_of_comparable (key := key) (fun e e' => h (st e) (st e')) b
    exact ⟨w, fun x y hd hr => ht x y hd (hw t x y hd.1 hd.2.1 hr)⟩
  intro H
  by_contra hn
  push Not at hn
  obtain ⟨i, j, hij, hji⟩ := hn
  obtain ⟨u, hi, hj⟩ := hI i j
  -- `none` reads whole `0` in the common upper state; `some g` reads reach in one of the two
  let two (g : Bool) : I := if g then j else i
  let st : Option Bool → I := fun e => e.elim u two
  let key : Option Bool → Key := fun e => e.elim (.constituent 0) fun _ => .reaches 1 1
  have hu (g : Bool) : two g ≤ u := by cases g <;> assumption
  have hne (g : Bool) : ¬ two (!g) ≤ two g := by cases g <;> assumption
  let q (l : Links I) : Prop := if (inEffect l.org (l.on u)).holds (.constituent 0) 0
    then (inEffect l.org (l.on j)).holds (.reaches 1 1) 0 else (inEffect l.org (l.on i)).holds (.reaches 1 1) 0
  have ha : (losing st key).adaptive (disagreements (· ∈ family I {0}) (q ∘ Prod.fst)) := by
    refine ⟨.ask none fun c => .ask (some (decide c)) fun _ => .done (), (separates_iff_resolves _ _ _).2 ?_⟩
    intro x y hx hy h
    have val (z : Links I × ℕ) (hz : z ∈ family I {0}) (g : Bool) :
        (losing st key).read (some g) ((losing st key).effect none z) =
          (inEffect z.1.org (z.1.on (two g))).holds (.reaches 1 1) 0 := by
      have := read_losing (st := st) (key := key) [none] (some g) z
      rw [Model.final_cons, Model.final_nil] at this
      rw [this, hz.2.2]
      congr 2
      ext a
      exact ⟨fun h => h.1, fun h => ⟨h, fun e he => by rw [List.mem_singleton.1 he]; exact hz.2.1 (hu g) h⟩⟩
    have cst (z : Links I × ℕ) (hz : z ∈ family I {0}) : (losing st key).read none z =
        (inEffect z.1.org (z.1.on u)).holds (.constituent 0) 0 := by
      change (inEffect z.1.org (z.1.on u)).holds (.constituent 0) z.2 = _
      rw [hz.2.2]
    simp only [Model.run, List.cons.injEq, and_true] at h
    obtain ⟨h1, h2⟩ := h
    rw [val x hx, val y hy, h1] at h2
    rw [cst x hx, cst y hy] at h1
    rw [cst y hy] at h2
    simp only [Function.comp_apply, q, h1]
    by_cases hc : (inEffect y.1.org (y.1.on u)).holds (.constituent 0) 0
    · simpa [hc, two] using h2
    · simpa [hc, two] using h2
  obtain ⟨w, hw⟩ := H _ st key 0 _ q ha
  -- the state tested first, if any
  obtain ⟨g, hg⟩ : ∃ g : Bool, ∀ p e, p ++ [e] <+: w → e = some (!g) → some g ∈ p := by
    clear hw
    induction w with
    | nil => exact ⟨true, fun p e h => by simp at h⟩
    | cons a w ih =>
      cases a with
      | none =>
        obtain ⟨g, hg⟩ := ih
        refine ⟨g, fun p e h he => ?_⟩
        cases p with
        | nil => obtain rfl := (List.cons_prefix_cons.1 h).1; cases he
        | cons a p => exact List.mem_cons_of_mem _ (hg p e (List.cons_prefix_cons.1 h).2 he)
      | some g =>
        refine ⟨g, fun p e h he => ?_⟩
        cases p with
        | nil =>
          obtain rfl := (List.cons_prefix_cons.1 h).1
          cases g <;> simp at he
        | cons a p => obtain rfl := (List.cons_prefix_cons.1 h).1; simp
  let x (v : Prop) : Links I × ℕ := (⟨small (!g), fun k => {a | a = ((2 : Fin 3), (1 : Fin 3)) ∧ v ∧ two (!g) ≤ k}⟩, 0)
  have hx (v : Prop) : x v ∈ family I {0} :=
    ⟨show (small (!g)).wellFormed = true by cases g <;> decide +kernel,
      fun _ _ h _ ha => ⟨ha.1, ha.2.1, ha.2.2.trans h⟩, rfl⟩
  have hq (v : Prop) : q (x v).1 ↔ v := by
    have hc := small_constituent (!g) ((x v).1.on u)
    have key : q (x v).1 = (inEffect (small (!g)) ((x v).1.on (two (!g)))).holds (.reaches 1 1) 0 := by
      cases g
      · exact ite_eq_left (hc.2 rfl)
      · exact ite_eq_right fun h => by simpa using hc.1 h
    rw [key]
    constructor
    · intro h
      by_contra hv
      rw [show (x v).1.on (two (!g)) = ∅ from Set.eq_empty_iff_forall_notMem.2 fun a ha => hv ha.2.1] at h
      exact small_not_reaches _ h
    · exact fun hv => small_reaches _ ⟨rfl, hv, le_rfl⟩
  refine hw (x True) (x False) ⟨hx _, hx _, fun h => ?_⟩ ?_
  · exact (hq False).1 ((iff_of_eq h).1 ((hq True).2 trivial))
  · refine ((losing st key).run_preset_eq_iff _ _ _).2 fun p e hpe => ?_
    rw [read_losing, read_losing]
    cases e with
    | none => exact propext ((small_constituent _ _).trans (small_constituent _ _).symm)
    | some g' =>
      have off (v : Prop) : {a | a ∈ (x v).1.on (st (some g')) ∧ ∀ e' ∈ p, a ∈ (x v).1.on (st e')} = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.2 fun a ha => ?_
        by_cases h : g' = g
        · subst h; exact hne _ ha.1.2.2
        · have : g' = !g := by cases g <;> cases g' <;> simp_all
          exact hne g (ha.2 _ (hg p _ hpe (by rw [this]))).2.2
      rw [off, off]

/-! ### Alterations that depend on what no test reads -/

namespace Pending

/-- A list of modes, the first in force, and a bit.  `none` reads the mode in force; `some i` reads the bit in mode `i`
and in the other mode shows nothing and removes the mode in force. -/
def model : Model (List Bool × Bool) (Option Bool) Prop where
  read
    | none, x => x.1.headD false = true
    | some i, x => x.1.headD false = i ∧ x.2 = true
  effect
    | none, x => x
    | some i, x => if x.1.headD false = i then x else (x.1.tail, x.2)

theorem effect_snd (e : Option Bool) (x : List Bool × Bool) : (model.effect e x).2 = x.2 := by
  cases e with
  | none => rfl
  | some i => simp only [model]; split_ifs <;> rfl

open Classical in
theorem adaptive_not_fixed :
    (∃ t, model.SettlesPresent Set.univ (partIssue Prod.snd) t) ∧
      ¬ ∃ w, model.SettlesPresent Set.univ (partIssue Prod.snd) (preset w) := by
  have hf (w : List (Option Bool)) (x : List Bool × Bool) : (model.final w x).2 = x.2 := by
    induction w generalizing x with
    | nil => rfl
    | cons e w ih => rw [Model.final_cons, ih, effect_snd]
  simp only [Model.settlesPresent_partIssue_iff, hf, Set.mem_univ, true_implies]
  constructor
  · refine ⟨.ask none fun m => .ask (some (decide m)) fun _ => .done (), ?_⟩
    rintro ⟨l, b⟩ ⟨l', b'⟩ h
    simp only [Model.run, model, List.cons.injEq, eq_iff_iff, and_true] at h
    obtain ⟨h1, h2⟩ := h
    cases hl : l.headD false <;> cases hl' : l'.headD false <;> simp_all
  · rintro ⟨w, hw⟩
    have key : ∃ l, model.run (preset w) (l, true) = model.run (preset w) (l, false) := by
      clear hw
      induction w with
      | nil => exact ⟨[], rfl⟩
      | cons e w ih =>
        obtain ⟨l, hl⟩ := ih
        cases e with
        | none => exact ⟨l, congrArg (List.cons _) hl⟩
        | some i =>
          refine ⟨(!i) :: l, ?_⟩
          have hi : (!i) ≠ i := by cases i <;> decide
          simpa [Model.run, preset, model, hi] using hl
    obtain ⟨l, hl⟩ := key
    exact Bool.noConfusion (hw _ _ hl)

/-- What shows in the wholes `0`, `1`, `2`: the mode in force, and the bit in the whole of that mode. -/
def shows (x : List Bool × Bool) : ℕ → Bool
  | 0 => x.1.headD false
  | 1 => x.1.headD false == false && x.2
  | _ => x.1.headD false == true && x.2

/-- An organization holding the bearer `0` in blob `3`, with the wholes `0`, `1`, `2` containing it when `shows` says
so.  The bearer of blob `4`, which nothing else contains, differs for every `x`. -/
def org (x : List Bool × Bool) : Org :=
  ⟨5, ⟨fun X => if X.1 < 3 ∧ shows x X.1 = true then [3] else [], fun _ _ => 0, []⟩,
    fun X => if X.1 = 3 then [0] else if X.1 = 4 then [Encodable.encode x + 1] else []⟩

theorem org_injective : Function.Injective org := by
  intro x y h
  have h' := congrArg (fun O : Org => if h : 4 < O.n then O.μ ⟨4, h⟩ else []) h
  simpa [org] using h'

theorem org_wellFormed (x : List Bool × Bool) : (org x).wellFormed = true := by
  refine (Reorganization.Refinement.wellFormed_iff _).2 ⟨?_, fun _ _ _ _ _ h => (h rfl).elim, ?_⟩
  · refine FinHigraph.acyclic_of_rank _ (r := fun X => if X.1 < 3 then 1 else 0) ?_
    intro X Y h
    change Y ∈ (if X.1 < 3 ∧ shows x X.1 = true then [(3 : Fin 5)] else []) at h
    split_ifs at h with hX
    · obtain rfl := List.mem_singleton.1 h
      simp [hX.1]
    · cases h
  · intro X Y b _ _ h h'
    change b ∈ (if X.1 = 3 then [0] else if X.1 = 4 then [Encodable.encode x + 1] else []) at h
    change b ∈ (if Y.1 = 3 then [0] else if Y.1 = 4 then [Encodable.encode x + 1] else []) at h'
    apply Fin.ext
    split_ifs at h h' <;> simp_all

theorem holds_org_iff (x : List Bool × Bool) {X : ℕ} (hX : X < 3) :
    (org x).atoms.holds (.constituent X) 0 ↔ shows x X = true := by
  constructor
  · rintro ⟨h, a, ha, -, hb⟩
    obtain rfl | ⟨c, hc, -⟩ := Relation.ReflTransGen.cases_head ha
    · change 0 ∈ (if X = 3 then [0] else if X = 4 then [Encodable.encode x + 1] else []) at hb
      rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hb
      cases hb
    · change c ∈ (if X < 3 ∧ shows x X = true then [(3 : Fin 5)] else []) at hc
      split_ifs at hc with hs
      · exact hs.2
      · cases hc
  · intro hs
    refine ⟨show X < 5 by omega, (3 : Fin 5), .single ?_, rfl, show 0 ∈ [0] by decide⟩
    change (3 : Fin 5) ∈ (if X < 3 ∧ shows x X = true then [(3 : Fin 5)] else [])
    rw [ite_eq_left ⟨hX, hs⟩]
    exact List.mem_singleton.2 rfl

/-- The relation each test reads. -/
def key : Option Bool → Key
  | none => .constituent 0
  | some false => .constituent 1
  | some true => .constituent 2

/-- The tests of `Pending.model` made on `org`, at the thing's bearer; the organization is altered and the thing stays
where it is. -/
noncomputable def altering : Model (Org × ℕ) (Option Bool) Prop where
  read e x := x.1.atoms.holds (key e) x.2
  effect e x := (org (model.effect e (Function.invFun org x.1)), x.2)

theorem altering_adaptive_not_fixed :
    (∀ x ∈ Set.range fun s => (org s, 0),
      x.1.wellFormed = true ∧ ∀ e, altering.effect e x ∈ Set.range fun s => (org s, 0)) ∧
      ∃ q : Org → Bool, Preserved altering.effect (partIssue (fun x => q x.1)) ∧
        (∃ t, altering.SettlesPresent (Set.range fun s => (org s, 0)) (partIssue fun x => q x.1) t) ∧
          ¬ ∃ w, altering.SettlesPresent (Set.range fun s => (org s, 0)) (partIssue fun x => q x.1) (preset w) := by
  have hinv := Function.leftInverse_invFun org_injective
  have hr (e : Option Bool) (s : List Bool × Bool) : altering.read e (org s, 0) = model.read e s := by
    apply propext
    rcases e with _ | _ | _
    · exact holds_org_iff s (by decide)
    · exact (holds_org_iff s (by decide)).trans (by simp [shows, model])
    · exact (holds_org_iff s (by decide)).trans (by simp [shows, model])
  have he (e : Option Bool) (s : List Bool × Bool) : altering.effect e (org s, 0) = (org (model.effect e s), 0) := by
    simp only [altering, hinv s]
  have hq : (fun x : Org × ℕ => (Function.invFun org x.1).2) ∘ (fun s => (org s, 0)) = Prod.snd :=
    funext fun s => congrArg Prod.snd (hinv s)
  refine ⟨?_, fun O => (Function.invFun org O).2, ?_, ?_⟩
  · rintro _ ⟨s, rfl⟩
    exact ⟨org_wellFormed s, fun e => ⟨_, (he e s).symm⟩⟩
  · rintro e S ⟨a, ha⟩
    refine ⟨a, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    change (Function.invFun org (org _)).2 = a
    rw [hinv, effect_snd]
    exact ha x hx
  · simp only [← Set.image_univ, Model.settlesPresent_map_iff (M := model) hr he, hq]
    exact adaptive_not_fixed

end Pending

end Cascade.Organization.Occupancy.LosingLinks
