import CascadeMemory.Inquiry.Wanted
import CascadeMemory.Records.Determination.DirectedNetworks

/-!
# Inclusion–exclusion coefficients of an undirected network

Each edge of a finite network can be used in both directions, and the question is whether the working edges join `s` to
`t`, for `s ≠ t`.  Up to a sign fixed by `T`, the coefficient at a nonempty set `T` of edges is the number of ways to
direct its edges so that there is no directed cycle and every edge lies on a directed walk from `s` to `t`
(`coeff_joins`).  So, unlike that of a directed network, it need not be `0`, `1` or `-1`: on the five edges of a bridge
it is `2` (`coeff_bridge`).

For the question whether the working edges connect all the vertices, `coeff_joins_all` states the corresponding formula
of Satyanarayana and Chang, as a `Wanted` not proved here, with the acyclic ways to direct the edges of `T` so that
every vertex is reached from `r`.  On the five edges of the bridge this coefficient is `4` (`coeff_bridge_all`).
-/

set_option autoImplicit false

namespace Cascade.Records.Determination

open Finset Relation

variable {V E : Type*} [Fintype E] [DecidableEq E]

/-- The two directed uses of each edge: `(e, false)` leads from `a e` to `b e`, and `(e, true)` back. -/
def arcSrc (a b : E → V) (p : E × Bool) : V := if p.2 then b p.1 else a p.1

@[inherit_doc arcSrc] def arcTgt (a b : E → V) (p : E × Bool) : V := if p.2 then a p.1 else b p.1

/-- "The working edges join `s` to `t`", each edge being usable in both directions. -/
noncomputable def joins (a b : E → V) (s t : V) (ω : E → Bool) : Bool :=
  connects (arcSrc a b) (arcTgt a b) s t fun p => ω p.1

theorem coeff_joins_eq_sum (a b : E → V) (s t : V) (T : Finset E) : coeff (joins a b s t) T =
    ∑ W : Finset (E × Bool) with W.image Prod.fst = T, coeff (connects (arcSrc a b) (arcTgt a b) s t) W := by
  refine coeff_unique _ (fun T => ∑ W : Finset (E × Bool) with W.image Prod.fst = T,
    coeff (connects (arcSrc a b) (arcTgt a b) s t) W) (fun ω => ?_) T
  have h := expansion (connects (arcSrc a b) (arcTgt a b) s t) fun p => ω p.1
  rw [show qv (joins a b s t) ω = _ from h, ← sum_fiberwise univ (fun W => W.image Prod.fst)]
  refine sum_congr rfl fun T _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun W hW => ?_
  obtain rfl := (mem_filter.1 hW).2
  congr 1
  simp [qv, allWork, or_imp]

open Classical in
theorem coeff_joins (a b : E → V) {s t : V} (hst : s ≠ t) {T : Finset E} (hT : T.Nonempty) :
    coeff (joins a b s t) T = (-1) ^ (#T + #((T.image a ∪ T.image b).erase s)) *
      #{W : Finset (E × Bool) | W.image Prod.fst = T ∧
        (∀ p ∈ W, ¬ Carries (arcSrc a b) (arcTgt a b) W (arcTgt a b p) (arcSrc a b p)) ∧
          ∀ p ∈ W, Carries (arcSrc a b) (arcTgt a b) W s (arcSrc a b p) ∧
            Carries (arcSrc a b) (arcTgt a b) W (arcTgt a b p) t} := by
  rw [coeff_joins_eq_sum, ← filter_filter, natCast_card_filter, mul_sum]
  refine sum_congr rfl fun W hW => ?_
  obtain rfl := (mem_filter.1 hW).2
  have key := coeff_connects_ne_zero_iff (arcSrc a b) (arcTgt a b) hst W
  rw [and_iff_right (image_nonempty.1 hT)] at key
  split_ifs with h
  swap
  · rw [not_not.1 (key.not.2 h), mul_zero]
  rw [coeff_connects_eq _ _ _ _ (key.2 h)]
  have hcard : #(W.image Prod.fst) = #W := card_image_of_injOn fun p hp q hq e => by
    by_contra hne
    refine h.1 p hp (.single ⟨q, hq, ?_⟩)
    rcases p with ⟨e, _ | _⟩ <;> rcases q with ⟨f, _ | _⟩ <;> simp_all [arcSrc, arcTgt]
  have himg : W.image (arcSrc a b) ∪ W.image (arcTgt a b) =
      (W.image Prod.fst).image a ∪ (W.image Prod.fst).image b := by
    ext v
    simp only [mem_image, mem_union, exists_exists_and_eq_and]
    constructor
    · rintro (⟨⟨e, _ | _⟩, hp, rfl⟩ | ⟨⟨e, _ | _⟩, hp, rfl⟩)
      exacts [.inl ⟨_, hp, rfl⟩, .inr ⟨_, hp, rfl⟩, .inr ⟨_, hp, rfl⟩, .inl ⟨_, hp, rfl⟩]
    · rintro (⟨⟨e, _ | _⟩, hp, rfl⟩ | ⟨⟨e, _ | _⟩, hp, rfl⟩)
      exacts [.inl ⟨_, hp, rfl⟩, .inr ⟨_, hp, rfl⟩, .inr ⟨_, hp, rfl⟩, .inl ⟨_, hp, rfl⟩]
  rw [image_tgt_of_coeff_connects_ne_zero _ _ _ _ (key.2 h), hcard, himg]; simp

open Classical in
def coeff_joins_all : Cascade.Wanted :=
  ⟨∀ (n m : ℕ) (a b : Fin m → Fin n) (r : Fin n) (T : Finset (Fin m)),
    coeff (fun ω => decide (∀ v, joins a b r v ω = true)) T = (-1) ^ (#T + n + 1) *
      #{W : Finset (Fin m × Bool) | W.image Prod.fst = T ∧
        (∀ p ∈ W, ¬ Carries (arcSrc a b) (arcTgt a b) W (arcTgt a b p) (arcSrc a b p)) ∧
          ∀ v, Carries (arcSrc a b) (arcTgt a b) W r v}⟩

section Bridge

/-- Which vertices the working edges of the bridge `0-1`, `0-2`, `1-2`, `1-3`, `2-3` join to `0`. -/
private def reach (ω : Fin 5 → Bool) : Fin 4 → Bool :=
  ![true, ω 0 || ω 1 && (ω 2 || ω 4 && ω 3), ω 1 || ω 0 && (ω 2 || ω 3 && ω 4),
    ω 0 && ω 3 || ω 1 && ω 4 || ω 0 && ω 2 && ω 4 || ω 1 && ω 2 && ω 3]

private lemma joins_bridge (ω : Fin 5 → Bool) (y : Fin 4) :
    joins ![0, 0, 1, 1, 2] ![1, 2, 2, 3, 3] (0 : Fin 4) y ω = reach ω y := by
  rw [Bool.eq_iff_iff]
  simp only [joins, connects, decide_eq_true_eq]
  constructor
  · have step : ∀ (ω : Fin 5 → Bool) (p : Fin 5 × Bool), ω p.1 = true →
        reach ω (arcSrc ![0, 0, 1, 1, 2] ![1, 2, 2, 3, 3] p) = true →
          reach ω (arcTgt ![0, 0, 1, 1, 2] ![1, 2, 2, 3, 3] p) = true := by decide +kernel
    intro h
    induction h with
    | refl => rfl
    | tail _ hs ih =>
      obtain ⟨p, hp, rfl, rfl⟩ := hs
      exact step ω p (by simpa [supp] using hp) ih
  · have arc (e : Fin 5) (r : Bool) (h : ω e = true) : (e, r) ∈ supp fun p : Fin 5 × Bool => ω p.1 := by
      simpa [supp] using h
    intro h
    fin_cases y <;> simp [reach] at h
    · exact .refl
    · rcases h with h | ⟨h, h' | ⟨h', h''⟩⟩
      · exact .single ⟨_, arc 0 false h, rfl, rfl⟩
      · exact .tail (.single ⟨_, arc 1 false h, rfl, rfl⟩) ⟨_, arc 2 true h', rfl, rfl⟩
      · exact .tail (.tail (.single ⟨_, arc 1 false h, rfl, rfl⟩) ⟨_, arc 4 false h', rfl, rfl⟩)
          ⟨_, arc 3 true h'', rfl, rfl⟩
    · rcases h with h | ⟨h, h' | ⟨h', h''⟩⟩
      · exact .single ⟨_, arc 1 false h, rfl, rfl⟩
      · exact .tail (.single ⟨_, arc 0 false h, rfl, rfl⟩) ⟨_, arc 2 false h', rfl, rfl⟩
      · exact .tail (.tail (.single ⟨_, arc 0 false h, rfl, rfl⟩) ⟨_, arc 3 false h', rfl, rfl⟩)
          ⟨_, arc 4 true h'', rfl, rfl⟩
    · rcases h with ((⟨h, h'⟩ | ⟨h, h'⟩) | ⟨⟨h, h'⟩, h''⟩) | ⟨⟨h, h'⟩, h''⟩
      · exact .tail (.single ⟨_, arc 0 false h, rfl, rfl⟩) ⟨_, arc 3 false h', rfl, rfl⟩
      · exact .tail (.single ⟨_, arc 1 false h, rfl, rfl⟩) ⟨_, arc 4 false h', rfl, rfl⟩
      · exact .tail (.tail (.single ⟨_, arc 0 false h, rfl, rfl⟩) ⟨_, arc 2 false h', rfl, rfl⟩)
          ⟨_, arc 4 false h'', rfl, rfl⟩
      · exact .tail (.tail (.single ⟨_, arc 1 false h, rfl, rfl⟩) ⟨_, arc 2 true h', rfl, rfl⟩)
          ⟨_, arc 3 false h'', rfl, rfl⟩

theorem coeff_bridge : coeff (joins ![0, 0, 1, 1, 2] ![1, 2, 2, 3, 3] (0 : Fin 4) 3) univ = 2 := by
  rw [show joins ![0, 0, 1, 1, 2] ![1, 2, 2, 3, 3] (0 : Fin 4) 3 = fun ω => reach ω 3 from
    funext fun ω => joins_bridge ω 3]
  decide +kernel

theorem coeff_bridge_all :
    coeff (fun ω => decide (∀ v, joins ![0, 0, 1, 1, 2] ![1, 2, 2, 3, 3] (0 : Fin 4) v ω = true)) univ = 4 := by
  simp only [joins_bridge]
  decide +kernel

end Bridge

end Cascade.Records.Determination
