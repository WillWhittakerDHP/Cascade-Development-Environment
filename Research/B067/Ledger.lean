import Mathlib
import Research.B067.Persistence

/-!
# B067 Part 3 — an exact summary: the fault ledger

Sources `σ` with costs `cost : σ → ℕ`; a base cost `b : H → ℕ` (e.g. `d * changes`). A labelled
report has a source and a violation indicator `viol : H → Bool`. An explanation is a pair
`(h, F)` of a history and a set of faulted sources. The **ledger** of a list of labelled reports
gives each explanation its cost `b h + Σ_{s ∈ F} cost s` if every report violated by `h` has its
source in `F`, and `⊤` otherwise.

The **per-source cost** `pcost xs h = b h + Σ` over the sources of reports violated by `h`.

* `ledger_perm` (3a): reading order of labelled reports is invisible to the ledger.
* `ledger_snoc`, `ledger_append` (3b): the ledger after a new report is a function of the ledger
  before and the report (`ledgerStep`).
* `pcost_isLeast`, `pcost_eq_inf` (3c): the per-source cost is the least ledger entry over `F`.
* `future_of_ledger_eq` (3d): equal ledgers give equal ledgers, costs, minimisers and answers
  after every continuation.
* (3e) closed sources: `reduced` minimises the ledger over subsets of a closed set `C` of sources;
  if no later report carries a source in `C`, it updates exactly (`reduced_append`), recovers the
  cost (`pcost_isLeast_reduced`) and so is future-exact (`future_of_reduced_eq`).
  `reduced_split` and `future_of_two_numbers`: if every source of the file is closed or equal to a
  single open `o`, two numbers per history (the reduced entry with `o` uncharged and with `o`
  charged) are a future-exact summary.

Unlike Part 1's continuations, the penalty a later report adds here depends on the earlier file
(a later report from an already-charged source adds nothing); this is why the cost alone is not
exact (Part 2b) and the ledger is.
-/

namespace B067.Ledger

open B067.Persistence

variable {H σ : Type*} [DecidableEq σ]

/-- A labelled report: a source and the histories violating it. -/
structure LReport (H σ : Type*) where
  src : σ
  viol : H → Bool

/-- `(h, F)` accounts for `r`: if `h` violates `r` then `r`'s source is faulted. -/
def Covers (F : Finset σ) (h : H) (r : LReport H σ) : Prop := r.viol h = true → r.src ∈ F

instance (F : Finset σ) (h : H) (r : LReport H σ) : Decidable (Covers F h r) := by
  unfold Covers; infer_instance

variable (b : H → ℕ) (cost : σ → ℕ)

/-- The ledger. -/
def ledger (xs : List (LReport H σ)) (e : H × Finset σ) : WithTop ℕ :=
  if ∀ r ∈ xs, Covers e.2 e.1 r then ((b e.1 + ∑ s ∈ e.2, cost s : ℕ) : WithTop ℕ) else ⊤

/-- Sources of the reports violated by `h`. -/
def violSrc (xs : List (LReport H σ)) (h : H) : Finset σ :=
  ((xs.filter (·.viol h)).map (·.src)).toFinset

/-- The per-source cost. -/
def pcost (xs : List (LReport H σ)) (h : H) : ℕ := b h + ∑ s ∈ violSrc xs h, cost s

/-- One step of the ledger. -/
def ledgerStep (r : LReport H σ) (Λ : H × Finset σ → WithTop ℕ) (e : H × Finset σ) :
    WithTop ℕ :=
  if Covers e.2 e.1 r then Λ e else ⊤

/-! ## (3a) order invariance -/

theorem ledger_perm {xs ys : List (LReport H σ)} (hp : xs.Perm ys) :
    ledger b cost xs = ledger b cost ys := by
  funext e
  have hiff : (∀ r ∈ xs, Covers e.2 e.1 r) ↔ (∀ r ∈ ys, Covers e.2 e.1 r) :=
    ⟨fun h r hr => h r (hp.mem_iff.2 hr), fun h r hr => h r (hp.mem_iff.1 hr)⟩
  unfold ledger
  by_cases hx : ∀ r ∈ xs, Covers e.2 e.1 r
  · rw [ite_eq_left hx, ite_eq_left (hiff.1 hx)]
  · rw [ite_eq_right hx, ite_eq_right (fun h => hx (hiff.2 h))]

/-! ## (3b) exact update -/

theorem ledger_append (xs ys : List (LReport H σ)) (e : H × Finset σ) :
    ledger b cost (xs ++ ys) e =
      if ∀ r ∈ ys, Covers e.2 e.1 r then ledger b cost xs e else ⊤ := by
  unfold ledger
  simp only [List.forall_mem_append]
  by_cases hy : ∀ r ∈ ys, Covers e.2 e.1 r
  · rw [ite_eq_left hy]
    by_cases hx : ∀ r ∈ xs, Covers e.2 e.1 r
    · rw [ite_eq_left ⟨hx, hy⟩, ite_eq_left hx]
    · rw [ite_eq_right (fun h => hx h.1), ite_eq_right hx]
  · rw [ite_eq_right hy, ite_eq_right (fun h => hy h.2)]

theorem ledger_snoc (xs : List (LReport H σ)) (r : LReport H σ) :
    ledger b cost (xs ++ [r]) = ledgerStep r (ledger b cost xs) := by
  funext e
  rw [ledger_append]
  simp [ledgerStep]

/-! ## (3c) the cost is the least ledger entry -/

lemma covers_violSrc (xs : List (LReport H σ)) (h : H) :
    ∀ r ∈ xs, Covers (violSrc xs h) h r := by
  intro r hr hv
  simp only [violSrc, List.mem_toFinset, List.mem_map, List.mem_filter]
  exact ⟨r, ⟨hr, hv⟩, rfl⟩

lemma violSrc_subset {xs : List (LReport H σ)} {h : H} {F : Finset σ}
    (hF : ∀ r ∈ xs, Covers F h r) : violSrc xs h ⊆ F := by
  intro s hs
  simp only [violSrc, List.mem_toFinset, List.mem_map, List.mem_filter] at hs
  obtain ⟨r, ⟨hr, hv⟩, rfl⟩ := hs
  exact hF r hr hv

lemma ledger_violSrc (xs : List (LReport H σ)) (h : H) :
    ledger b cost xs (h, violSrc xs h) = pcost b cost xs h := by
  unfold ledger
  rw [ite_eq_left (covers_violSrc xs h)]
  rfl

lemma pcost_le_ledger (xs : List (LReport H σ)) (h : H) (F : Finset σ) :
    (pcost b cost xs h : WithTop ℕ) ≤ ledger b cost xs (h, F) := by
  unfold ledger
  split_ifs with hF
  · have := Finset.sum_le_sum_of_subset (f := cost) (violSrc_subset hF)
    exact_mod_cast Nat.add_le_add_left this (b h)
  · exact le_top

/-- **(3c)** The per-source cost is the least ledger entry at `h`. -/
theorem pcost_isLeast (xs : List (LReport H σ)) (h : H) :
    IsLeast (Set.range fun F => ledger b cost xs (h, F)) (pcost b cost xs h) :=
  ⟨⟨violSrc xs h, ledger_violSrc b cost xs h⟩, by
    rintro _ ⟨F, rfl⟩; exact pcost_le_ledger b cost xs h F⟩

/-- **(3c), finite form.** -/
theorem pcost_eq_inf [Fintype σ] (xs : List (LReport H σ)) (h : H) :
    (pcost b cost xs h : WithTop ℕ) = Finset.univ.inf fun F => ledger b cost xs (h, F) :=
  le_antisymm (Finset.le_inf fun F _ => pcost_le_ledger b cost xs h F)
    ((Finset.inf_le (Finset.mem_univ (violSrc xs h))).trans (ledger_violSrc b cost xs h).le)

/-! ## (3d) future exactness -/

lemma pcost_eq_of_ledger_eq {xs xs' : List (LReport H σ)}
    (he : ledger b cost xs = ledger b cost xs') : pcost b cost xs = pcost b cost xs' := by
  funext h
  have h1 := pcost_isLeast b cost xs h
  have h2 := pcost_isLeast b cost xs' h
  rw [he] at h1
  exact_mod_cast h1.unique h2

/-- **(3d)** Equal ledgers stay equal under every continuation, and so do the per-source costs,
the minimiser sets and the present answers (for every projection). -/
theorem future_of_ledger_eq {xs xs' : List (LReport H σ)}
    (he : ledger b cost xs = ledger b cost xs') (ys : List (LReport H σ)) :
    ledger b cost (xs ++ ys) = ledger b cost (xs' ++ ys) ∧
      pcost b cost (xs ++ ys) = pcost b cost (xs' ++ ys) ∧
      best (pcost b cost (xs ++ ys)) = best (pcost b cost (xs' ++ ys)) ∧
      ∀ {α : Type*} (π : H → α), ans π (pcost b cost (xs ++ ys)) = ans π (pcost b cost (xs' ++ ys)) := by
  have hl : ledger b cost (xs ++ ys) = ledger b cost (xs' ++ ys) := by
    funext e; rw [ledger_append, ledger_append, he]
  have hc := pcost_eq_of_ledger_eq b cost hl
  exact ⟨hl, hc, by rw [hc], fun π => by rw [hc]⟩

/-! ## (3e) closed sources -/

/-- The ledger minimised over the closed coordinates `K ⊆ C`. -/
def reduced (C : Finset σ) (xs : List (LReport H σ)) (e : H × Finset σ) : WithTop ℕ :=
  C.powerset.inf fun K => ledger b cost xs (e.1, e.2 ∪ K)

lemma covers_union_iff {G K : Finset σ} {h : H} {r : LReport H σ} (hr : r.src ∉ K) :
    Covers (G ∪ K) h r ↔ Covers G h r := by
  unfold Covers
  simp only [Finset.mem_union]
  constructor
  · intro hc hv; exact (hc hv).resolve_right hr
  · intro hc hv; exact Or.inl (hc hv)

/-- **(3e) exact update of the reduced ledger** by later reports whose sources are open. -/
theorem reduced_append (C : Finset σ) (xs ys : List (LReport H σ))
    (hys : ∀ r ∈ ys, r.src ∉ C) (e : H × Finset σ) :
    reduced b cost C (xs ++ ys) e =
      if ∀ r ∈ ys, Covers e.2 e.1 r then reduced b cost C xs e else ⊤ := by
  unfold reduced
  have key : ∀ K ∈ C.powerset, ledger b cost (xs ++ ys) (e.1, e.2 ∪ K) =
      if ∀ r ∈ ys, Covers e.2 e.1 r then ledger b cost xs (e.1, e.2 ∪ K) else ⊤ := by
    intro K hK
    rw [ledger_append]
    have : (∀ r ∈ ys, Covers (e.2 ∪ K) e.1 r) ↔ ∀ r ∈ ys, Covers e.2 e.1 r :=
      forall₂_congr fun r hr =>
        covers_union_iff (fun hK' => hys r hr (Finset.mem_powerset.1 hK hK'))
    simp only [this]
  rw [Finset.inf_congr rfl key]
  by_cases hc : ∀ r ∈ ys, Covers e.2 e.1 r
  · simp only [ite_eq_left hc]
  · simp only [ite_eq_right hc, Finset.inf_top]

lemma pcost_le_reduced (C : Finset σ) (xs : List (LReport H σ)) (e : H × Finset σ) :
    (pcost b cost xs e.1 : WithTop ℕ) ≤ reduced b cost C xs e :=
  Finset.le_inf fun _ _ => pcost_le_ledger b cost xs e.1 _

/-- **(3e) recovery.** The cost is the least reduced entry over open sets `G` (disjoint from
`C`). -/
theorem pcost_isLeast_reduced (C : Finset σ) (xs : List (LReport H σ)) (h : H) :
    IsLeast ((fun G => reduced b cost C xs (h, G)) '' {G | Disjoint G C})
      (pcost b cost xs h) := by
  refine ⟨⟨violSrc xs h \ C, Finset.sdiff_disjoint, le_antisymm ?_ ?_⟩, ?_⟩
  · have hK : violSrc xs h ∩ C ∈ C.powerset :=
      Finset.mem_powerset.2 Finset.inter_subset_right
    refine (Finset.inf_le hK).trans (le_of_eq ?_)
    show ledger b cost xs (h, violSrc xs h \ C ∪ violSrc xs h ∩ C) = _
    rw [Finset.sdiff_union_inter]
    exact ledger_violSrc b cost xs h
  · exact pcost_le_reduced b cost C xs (h, _)
  · rintro _ ⟨G, -, rfl⟩; exact pcost_le_reduced b cost C xs (h, G)

/-- **(3e) future exactness of the reduced ledger.** If two files have the same reduced ledger on
open sets, they have the same per-source cost (hence minimisers and answers) after every
continuation whose sources are all open. -/
theorem future_of_reduced_eq (C : Finset σ) {xs xs' : List (LReport H σ)}
    (he : ∀ h G, Disjoint G C → reduced b cost C xs (h, G) = reduced b cost C xs' (h, G))
    (ys : List (LReport H σ)) (hys : ∀ r ∈ ys, r.src ∉ C) :
    pcost b cost (xs ++ ys) = pcost b cost (xs' ++ ys) := by
  funext h
  have h1 := pcost_isLeast_reduced b cost C (xs ++ ys) h
  have h2 := pcost_isLeast_reduced b cost C (xs' ++ ys) h
  have hs : ((fun G => reduced b cost C (xs ++ ys) (h, G)) '' {G | Disjoint G C}) =
      ((fun G => reduced b cost C (xs' ++ ys) (h, G)) '' {G | Disjoint G C}) := by
    apply Set.image_congr
    intro G hG
    show reduced b cost C (xs ++ ys) (h, G) = reduced b cost C (xs' ++ ys) (h, G)
    rw [reduced_append b cost C xs ys hys, reduced_append b cost C xs' ys hys, he h G hG]
  rw [hs] at h1
  exact_mod_cast h1.unique h2

/-! ### Two numbers per history -/

/-- Adding sources that no report of the file carries adds their cost. -/
lemma ledger_add_absent (xs : List (LReport H σ)) (h : H) (F E : Finset σ)
    (hE : ∀ r ∈ xs, r.src ∉ E) (hd : Disjoint F E) :
    ledger b cost xs (h, F ∪ E) = ledger b cost xs (h, F) + ((∑ s ∈ E, cost s : ℕ) : WithTop ℕ) := by
  unfold ledger
  have : (∀ r ∈ xs, Covers (F ∪ E) h r) ↔ ∀ r ∈ xs, Covers F h r :=
    forall₂_congr fun r hr => covers_union_iff (hE r hr)
  simp only [this]
  split_ifs
  · rw [Finset.sum_union hd]; push_cast; ring
  · simp

lemma inf_add_const {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → WithTop ℕ)
    (c : WithTop ℕ) : s.inf (fun i => f i + c) = s.inf f + c := by
  obtain ⟨i, hi, hfi⟩ := Finset.exists_mem_eq_inf s hs f
  apply le_antisymm
  · rw [hfi]; exact Finset.inf_le hi
  · exact Finset.le_inf fun j hj => add_le_add_left (Finset.inf_le hj) c

/-- **Two numbers per history.** Suppose every source of the file `xs` is closed (in `C`) or is
the single source `o`. Then on every open set `G` the reduced ledger is the reduced entry
at `G ∩ {o}` (that is: `o` charged or not) plus the cost of the remaining (absent) sources. -/
theorem reduced_split (C : Finset σ) (o : σ) (xs : List (LReport H σ))
    (hxs : ∀ r ∈ xs, r.src ∈ C ∨ r.src = o) (h : H) (G : Finset σ) (hG : Disjoint G C) :
    reduced b cost C xs (h, G) =
      reduced b cost C xs (h, G.filter (· = o)) + ((∑ s ∈ G.filter (· ≠ o), cost s : ℕ) : WithTop ℕ) := by
  unfold reduced
  rw [← inf_add_const _ ⟨∅, Finset.empty_mem_powerset C⟩]
  apply Finset.inf_congr rfl
  intro K hK
  have hKC := Finset.mem_powerset.1 hK
  simp only
  have hsplit : G ∪ K = (G.filter (· = o) ∪ K) ∪ G.filter (· ≠ o) := by
    ext s; simp only [Finset.mem_union, Finset.mem_filter]; by_cases hs : s = o <;> tauto
  rw [hsplit, ledger_add_absent]
  · intro r hr hrE
    rw [Finset.mem_filter] at hrE
    rcases hxs r hr with hc | hc
    · exact Finset.disjoint_left.1 hG hrE.1 hc
    · exact hrE.2 hc
  · rw [Finset.disjoint_left]
    intro s hs hs'
    rw [Finset.mem_filter] at hs'
    rcases Finset.mem_union.1 hs with hs | hs
    · exact hs'.2 (Finset.mem_filter.1 hs).2
    · exact Finset.disjoint_left.1 hG hs'.1 (hKC hs)

lemma filter_eq_o (G : Finset σ) (o : σ) :
    G.filter (· = o) = ∅ ∨ G.filter (· = o) = {o} := by
  by_cases h : o ∈ G
  · right; ext s; simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · exact fun h => h.2
    · rintro rfl; exact ⟨h, rfl⟩
  · left; ext s; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    rintro hs rfl; exact h hs

/-- **Two numbers per history suffice.** If both files carry only closed sources and the open
source `o`, and agree on the two numbers `reduced (h, ∅)` (`o` uncharged) and `reduced (h, {o})`
(`o` charged) for every `h`, then their per-source costs agree after every continuation whose
sources are open. -/
theorem future_of_two_numbers (C : Finset σ) (o : σ) {xs xs' : List (LReport H σ)}
    (hxs : ∀ r ∈ xs, r.src ∈ C ∨ r.src = o) (hxs' : ∀ r ∈ xs', r.src ∈ C ∨ r.src = o)
    (h0 : ∀ h, reduced b cost C xs (h, ∅) = reduced b cost C xs' (h, ∅))
    (h1 : ∀ h, reduced b cost C xs (h, {o}) = reduced b cost C xs' (h, {o}))
    (ys : List (LReport H σ)) (hys : ∀ r ∈ ys, r.src ∉ C) :
    pcost b cost (xs ++ ys) = pcost b cost (xs' ++ ys) := by
  refine future_of_reduced_eq b cost C (fun h G hG => ?_) ys hys
  rw [reduced_split b cost C o xs hxs h G hG, reduced_split b cost C o xs' hxs' h G hG]
  rcases filter_eq_o G o with e | e <;> rw [e]
  · rw [h0]
  · rw [h1]

end B067.Ledger
