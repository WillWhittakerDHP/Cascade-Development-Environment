import CascadeMemory.Organization.Redescription.JointRefutation
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.Halting

/-!
# Deciding joint conservativity

For a coarse presentation with sound containment, whether a coarsening is jointly conservative depends only on the two
presentations (`jointConservative_congr`).  The pairs of presentations that have a jointly conservative coarsening, the
coarse one with sound containment, form a decidable set iff the stage at which a failure is refuted has a computable
bound in their sizes (`computable_jointConservative_iff`).  So they form a decidable set if `refutation_bounded` holds
(`computable_jointConservative_of_refutation_bounded`).  Presentations are coded by their eight lists (`fields`); the
test at a stage (`refutedB_iff`) and the existence of a coarsening (`coarsensB_iff`) are primitive recursive.
-/

set_option autoImplicit false

namespace Cascade.Organization.Redescription.Decidability

open _root_.Form _root_.Form.Pres _root_.Organization.Redescription.Gen _root_.Organization.Redescription.Joint
open Cascade.Form.Pres (finComp profileBound realizes_iff)

/-- The lists of a presentation, in order. -/
def fields : Pres ≃ List ℕ × List Edge × List ℕ × List ℕ × List ℕ × List Edge × List Edge × List Edge where
  toFun P := (P.refs, P.parent, P.openI, P.closedB, P.unsettled, P.known, P.possible, P.excluded)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Primcodable Pres := Primcodable.ofEquiv _ fields

section

open Primrec

variable {α : Type} [Primcodable α] {P Q : α → Pres} {x y : α → ℕ} {l : α → List ℕ} {oa oc : α → Option ℕ}

private theorem mem_nat (hx : Primrec x) (hl : Primrec l) : Primrec fun a => decide (x a ∈ l a) :=
  (list_any hl (p := fun a y => y == x a) (Primrec.beq.comp snd (hx.comp fst))).of_eq fun a => by
    rw [Bool.eq_iff_iff]; simp

private theorem mem_edge {e : α → Edge} {l : α → List Edge} (hx : Primrec e) (hl : Primrec l) :
    Primrec fun a => decide (e a ∈ l a) :=
  (list_any hl (p := fun a y => y == e a) (Primrec.beq.comp snd (hx.comp fst))).of_eq fun a => by
    rw [Bool.eq_iff_iff]; simp

private theorem refs (h : Primrec P) : Primrec fun a => (P a).refs := fst.comp (of_equiv.comp h)
private theorem parent (h : Primrec P) : Primrec fun a => (P a).parent := (fst.comp snd).comp (of_equiv.comp h)
private theorem openI (h : Primrec P) : Primrec fun a => (P a).openI :=
  (fst.comp (snd.comp snd)).comp (of_equiv.comp h)
private theorem closedB (h : Primrec P) : Primrec fun a => (P a).closedB :=
  (fst.comp (snd.comp (snd.comp snd))).comp (of_equiv.comp h)
private theorem unsettled (h : Primrec P) : Primrec fun a => (P a).unsettled :=
  (fst.comp (snd.comp (snd.comp (snd.comp snd)))).comp (of_equiv.comp h)
private theorem known (h : Primrec P) : Primrec fun a => (P a).known :=
  (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))).comp (of_equiv.comp h)
private theorem possible (h : Primrec P) : Primrec fun a => (P a).possible :=
  (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd)))))).comp (of_equiv.comp h)
private theorem excluded (h : Primrec P) : Primrec fun a => (P a).excluded :=
  (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd)))))).comp (of_equiv.comp h)

private theorem isEq {β : Type} [Primcodable β] [BEq β] [LawfulBEq β] {f g : α → β} (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => f a == g a := by
  classical exact (Primrec.beq.comp hf hg).of_eq fun a => by rw [Bool.eq_iff_iff]; simp
private theorem band {f g : α → Bool} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a && g a :=
  Primrec.and.comp hf hg
private theorem bor {f g : α → Bool} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a || g a :=
  Primrec.or.comp hf hg
private theorem bnot {f : α → Bool} (hf : Primrec f) : Primrec fun a => !f a := Primrec.not.comp hf
private theorem pfst {β γ : Type} [Primcodable β] [Primcodable γ] {f : α → β × γ} (hf : Primrec f) :
    Primrec fun a => (f a).1 := fst.comp hf
private theorem psnd {β γ : Type} [Primcodable β] [Primcodable γ] {f : α → β × γ} (hf : Primrec f) :
    Primrec fun a => (f a).2 := snd.comp hf
private theorem psome {β : Type} [Primcodable β] {f : α → β} (hf : Primrec f) : Primrec fun a => some (f a) :=
  option_some.comp hf
private theorem all {β : Type} [Primcodable β] {f : α → List β} {p : α → β → Bool} (hf : Primrec f)
    (hp : Primrec fun q : α × β => p q.1 q.2) : Primrec fun a => (f a).all (p a) := list_all hf hp
private theorem any {β : Type} [Primcodable β] {f : α → List β} {p : α → β → Bool} (hf : Primrec f)
    (hp : Primrec fun q : α × β => p q.1 q.2) : Primrec fun a => (f a).any (p a) := list_any hf hp
private theorem filt {β : Type} [Primcodable β] {f : α → List β} {p : α → β → Bool} (hf : Primrec f)
    (hp : Primrec fun q : α × β => p q.1 q.2) : Primrec fun a => (f a).filter (p a) :=
  (list_flatMap hf (g := fun a b => cond (p a b) [b] []) (cond hp (list_cons.comp snd (const [])) (const []))).of_eq
    fun a => by induction f a with
      | nil => rfl
      | cons b l ih => cases h : p a b <;> simp_all

private theorem hasChild (hP : Primrec P) (hx : Primrec x) : Primrec fun a => (P a).hasChild (x a) :=
  any (parent hP) (isEq (snd.comp snd) (hx.comp fst))

private theorem isHolder (hP : Primrec P) (hx : Primrec x) : Primrec fun a => (P a).isHolder (x a) :=
  band (mem_nat hx (refs hP)) (bor (mem_nat hx (openI hP)) (bnot (hasChild hP hx)))

private theorem isPoint (hP : Primrec P) (hx : Primrec x) : Primrec fun a => (P a).isPoint (x a) :=
  band (band (mem_nat hx (refs hP)) (bnot (mem_nat hx (openI hP)))) (bnot (hasChild hP hx))

private theorem holders (hP : Primrec P) : Primrec fun a => (P a).holders :=
  filt (refs hP) (isHolder (hP.comp fst) snd)

private theorem parentOf (hP : Primrec P) (hx : Primrec x) : Primrec fun a => (P a).parentOf (x a) :=
  (listLookup.comp hx (parent hP)).of_eq fun a => by
    unfold Pres.parentOf
    induction (P a).parent with
    | nil => rfl
    | cons p l ih =>
      obtain ⟨u, v⟩ := p
      by_cases h : u = x a
      · subst h; simp
      · simpa [List.lookup_cons, h, beq_false_of_ne (Ne.symm h)] using ih

/-- One step up the declared containment, recording the referents passed. -/
def climb (P : Pres) : List ℕ × Option ℕ → List ℕ × Option ℕ
  | (l, none) => (l, none)
  | (l, some o) => (l ++ [o], P.parentOf o)

private theorem climb_iterate (P : Pres) (k : ℕ) : ∀ l o, ((climb P)^[k + 1] (l, some o)).1 = l ++ P.upsF k o := by
  have h0 (k : ℕ) (l : List ℕ) : (climb P)^[k] (l, none) = (l, none) := Function.iterate_fixed rfl k
  induction k with
  | zero => intro l o; rfl
  | succ k ih =>
    intro l o
    rw [Function.iterate_succ_apply]
    simp only [climb, upsF]
    cases P.parentOf o with
    | none => rw [h0]
    | some w => rw [ih]; simp

private theorem ups (hP : Primrec P) (hx : Primrec x) : Primrec fun a => (P a).ups (x a) := by
  have hs : Primrec₂ fun (a : α) (s : List ℕ × Option ℕ) => climb (P a) s :=
    (option_casesOn (o := fun q : α × List ℕ × Option ℕ => q.2.2) (snd.comp snd)
      (f := fun q => (q.2.1, none)) (((fst.comp snd)).pair (const none))
      (g := fun q o => (q.2.1 ++ [o], (P q.1).parentOf o))
      ((list_append.comp (fst.comp (snd.comp fst)) (list_cons.comp snd (const []))).pair
        (parentOf (hP.comp (fst.comp fst)) snd))).of_eq fun ⟨a, l, o⟩ => by cases o <;> rfl
  exact (fst.comp (nat_iterate (succ.comp (list_length.comp (refs hP))) ((const []).pair (psome hx)) hs)).of_eq
    fun a => by rw [climb_iterate]; rfl

private theorem upsO (hP : Primrec P) (ho : Primrec oa) : Primrec fun a => (P a).upsO (oa a) :=
  (option_casesOn ho (const []) (g := fun a o => (P a).ups o) (ups (hP.comp fst) snd)).of_eq fun a => by
    cases oa a <;> rfl

private theorem lic (hP : Primrec P) (ha : Primrec oa) (hc : Primrec oc) :
    Primrec fun a => (P a).lic (oa a) (oc a) := by
  have ua := upsO hP ha
  have uc := upsO hP hc
  refine band (bnot (any (excluded hP) (band (mem_nat (fst.comp snd) (ua.comp fst))
    (mem_nat (snd.comp snd) (uc.comp fst))))) (all (closedB hP) (bor (isEq (mem_nat snd (ua.comp fst))
      (mem_nat snd (uc.comp fst))) (any (possible (hP.comp fst)) (band (band
        (mem_nat (fst.comp snd) (ua.comp (fst.comp fst))) (mem_nat (snd.comp snd) (uc.comp (fst.comp fst))))
        (bnot (isEq (mem_nat (snd.comp fst) (ups (hP.comp (fst.comp fst)) (fst.comp snd)))
          (mem_nat (snd.comp fst) (ups (hP.comp (fst.comp fst)) (snd.comp snd)))))))))

private theorem struct (hP : Primrec P) : Primrec fun a => (P a).struct := by
  have h1 : Primrec fun q : α × ℕ => (P q.1).ups q.2 := ups (hP.comp fst) snd
  refine all (refs hP) (all h1 (band (band (mem_nat snd (refs (hP.comp (fst.comp fst))))
    (all (ups (hP.comp (fst.comp fst)) snd) (mem_nat snd (h1.comp (fst.comp fst)))))
    (bor (isEq snd (snd.comp fst)) (any (h1.comp fst)
      (isEq (parentOf (hP.comp (fst.comp (fst.comp fst))) snd) (psome (snd.comp fst)))))))

private theorem le {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun a => decide (f a ≤ g a) :=
  (nat_le.comp hf hg).decide

/-! ## Situations given by tables -/

/-- The situation on the leaves `0, …, N - 1` with owners looked up in `o` and connections `e`. -/
def tab (N : ℕ) (o e : List Edge) : Comp := ⟨List.range N, fun a => o.lookup a, e⟩

variable {N n : α → ℕ} {o e : α → List Edge}

private theorem denB (hP : Primrec P) (ho : Primrec o) (hx : Primrec x) (hy : Primrec y) :
    Primrec fun a => (P a).denB (tab (N a) (o a) (e a)) (x a) (y a) :=
  (option_casesOn (listLookup.comp hy ho) (const false) (g := fun a w => decide (x a ∈ (P a).ups w))
    (mem_nat (hx.comp fst) (ups (hP.comp fst) snd))).of_eq fun a => by
      simp only [Pres.denB, tab]; cases (o a).lookup (y a) <;> rfl

private theorem completesB (hP : Primrec P) (hN : Primrec N) (ho : Primrec o) (he : Primrec e) :
    Primrec fun a => (P a).completesB (tab (N a) (o a) (e a)) := by
  have hr : Primrec fun a => List.range (N a) := list_range.comp hN
  have h1 : Primrec fun q : α × ℕ => (match (o q.1).lookup q.2 with
      | none => true
      | some w => (P q.1).isHolder w && (!(P q.1).isPoint w || q.2 == w) : Bool) :=
    (option_casesOn (listLookup.comp snd (ho.comp fst)) (const true)
      (g := fun q w => (P q.1).isHolder w && (!(P q.1).isPoint w || q.2 == w))
      (band (isHolder (hP.comp (fst.comp fst)) snd) (bor (bnot (isPoint (hP.comp (fst.comp fst)) snd))
        (isEq (snd.comp fst) snd)))).of_eq fun q => by cases (o q.1).lookup q.2 <;> rfl
  refine band (band (band (band ?_ (all hr h1)) ?_) ?_) ?_
  · exact all he (band (mem_nat (fst.comp snd) (hr.comp fst)) (mem_nat (snd.comp snd) (hr.comp fst)))
  · exact all (refs hP) (bor (mem_nat snd (unsettled (hP.comp fst))) (any (hr.comp fst)
      (denB (hP.comp (fst.comp fst)) (ho.comp (fst.comp fst)) (snd.comp fst) snd)))
  · exact all he (lic (hP.comp fst) (listLookup.comp (fst.comp snd) (ho.comp fst))
      (listLookup.comp (snd.comp snd) (ho.comp fst)))
  · exact all (known hP) (any (he.comp fst) (band
      (denB (hP.comp (fst.comp fst)) (ho.comp (fst.comp fst)) (fst.comp (snd.comp fst)) (fst.comp snd))
      (denB (hP.comp (fst.comp fst)) (ho.comp (fst.comp fst)) (snd.comp (snd.comp fst)) (snd.comp snd))))

private theorem dedup (hl : Primrec l) : Primrec fun a => (l a).dedup :=
  (list_foldr hl (const []) (h := fun _ s => cond (decide (s.1 ∈ s.2)) s.2 (s.1 :: s.2))
    (cond (mem_nat (fst.comp snd) (snd.comp snd)) (snd.comp snd)
      (list_cons.comp (fst.comp snd) (snd.comp snd)))).of_eq fun a => by
    induction l a with
    | nil => rfl
    | cons b l ih =>
      rw [List.foldr_cons, ih]
      by_cases h : b ∈ l
      · simp [h, List.dedup_cons_of_mem]
      · simp [h, List.dedup_cons_of_notMem]

private theorem layer (he : Primrec e) (hl : Primrec l) (hn : Primrec n) :
    Primrec fun a => layer (e a) (l a) (n a) := by
  have hs : Primrec₂ fun (a : α) (X : List ℕ) => succs (e a) X :=
    dedup (list_map (filt (he.comp fst) (mem_nat (fst.comp snd) (snd.comp fst))) (snd.comp snd))
  refine (nat_iterate hn hl hs).of_eq fun a => ?_
  induction n a with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih]; rfl

private theorem routeB {S T : α → List ℕ} (he : Primrec e) (hS : Primrec S) (hT : Primrec T) (hn : Primrec n) :
    Primrec fun a => routeB (e a) (S a) (T a) (n a) :=
  (any (p := fun a i => (_root_.Form.layer (e a) (S a) (i + 1)).any fun c => decide (c ∈ T a)) (list_range.comp hn)
    (any (layer (he.comp fst) (hS.comp fst) (succ.comp snd)) (mem_nat snd (hT.comp (fst.comp fst))))).of_eq
    fun a => by
      rw [Bool.eq_iff_iff, _root_.Form.routeB, List.any_eq_true, List.any_eq_true]
      refine exists_congr fun i => and_congr_right fun hi => ?_
      rw [layers_getD _ _ _ _ (by have := List.mem_range.1 hi; omega)]

private theorem distB (hP : Primrec P) (hN : Primrec N) (ho : Primrec o) (he : Primrec e) (hx : Primrec x)
    (hy : Primrec y) : Primrec fun a => (P a).distB (tab (N a) (o a) (e a)) (x a) (y a) := by
  have hS {z : α → ℕ} (hz : Primrec z) : Primrec fun a => (List.range (N a)).filter fun b =>
      [z a].any fun x => (P a).denB (tab (N a) (o a) (e a)) x b :=
    filt (list_range.comp hN) (any (list_cons.comp (hz.comp fst) (const []))
      (denB (hP.comp (fst.comp fst)) (ho.comp (fst.comp fst)) snd (snd.comp fst)))
  refine (option_map (list_head?.comp (filt (p := fun a i => (P a).ansB (tab (N a) (o a) (e a)) [x a] [y a] (i + 1))
    (list_range.comp (list_length.comp he)) ?_)) (succ.comp snd).to₂).of_eq fun a => by
      rw [List.head?_filter]; rfl
  exact routeB (he.comp fst) ((hS hx).comp fst) ((hS hy).comp fst) (succ.comp snd)

/-- The sublists of the pairs from two lists. -/
def tables (A B : List ℕ) : List (List Edge) := (A ×ˢ B).sublists'

private theorem prod {β γ : Type} [Primcodable β] [Primcodable γ] {f : α → List β} {g : α → List γ} (hf : Primrec f)
    (hg : Primrec g) : Primrec fun a => f a ×ˢ g a :=
  list_flatMap hf (g := fun a b => (g a).map (Prod.mk b)) (list_map (hg.comp fst) ((snd.comp fst).pair snd))

private theorem prim_tables {A B : α → List ℕ} (hA : Primrec A) (hB : Primrec B) :
    Primrec fun a => tables (A a) (B a) :=
  (list_foldr (prod hA hB) (const [[]]) (h := fun _ s => s.2 ++ s.2.map (List.cons s.1))
    (list_append.comp (snd.comp snd) (list_map (snd.comp snd)
      (list_cons.comp (fst.comp (snd.comp fst)) snd).to₂))).of_eq fun a => by
      unfold tables
      induction A a ×ˢ B a with
      | nil => rfl
      | cons p l ih => rw [List.foldr_cons, ih, List.sublists'_cons]

/-! ## The test at a stage -/

/-- The test for `Refuted`, over tables. -/
def refutedB (P Pc : Pres) (n : ℕ) : Bool :=
  let T (Q : Pres) := tables (List.range (profileBound Q Pc.refs.length n))
    (List.range (profileBound Q Pc.refs.length n))
  (T Pc).any fun o => (T Pc).any fun e =>
    let G := tab (profileBound Pc Pc.refs.length n) o e
    Pc.completesB G &&
      Pc.refs.all (fun x => Pc.refs.all fun y => ((Pc.distB G x y).toList.all fun d => decide (d ≤ n))) &&
      !(T P).any fun o' => (T P).any fun e' =>
        let H := tab (profileBound P Pc.refs.length n) o' e'
        P.completesB H && Pc.refs.all fun x => Pc.refs.all fun y => P.distB H x y == Pc.distB G x y

private theorem bound (hP : Primrec P) (hx : Primrec x) (hn : Primrec n) :
    Primrec fun a => profileBound (P a) (x a) (n a) :=
  (nat_add.comp (succ.comp (list_sum (refs hP))) (nat_add.comp (nat_add.comp
    (nat_mul.comp (nat_mul.comp hx hx) (succ.comp hn)) (list_length.comp (refs hP)))
    (nat_mul.comp (const 2) (list_length.comp (known hP))))).of_eq fun a => by simp [profileBound, sq]

private theorem prim_refutedB (hP : Primrec P) (hQ : Primrec Q) (hn : Primrec n) :
    Primrec fun a => refutedB (P a) (Q a) (n a) := by
  have hr := refs hQ
  have hb {R : α → Pres} (hR : Primrec R) := bound hR (list_length.comp hr) hn
  have ht {R : α → Pres} (hR : Primrec R) := prim_tables (list_range.comp (hb hR)) (list_range.comp (hb hR))
  have f2 : Primrec fun q : (α × List Edge) × List Edge => q.1.1 := fst.comp fst
  have f4 : Primrec fun q : (((α × List Edge) × List Edge) × ℕ) × ℕ => q.1.1.1.1 := f2.comp (fst.comp fst)
  have f5 : Primrec fun q : ((((α × List Edge) × List Edge) × List Edge) × List Edge) => q.1.1.1.1 :=
    f2.comp (fst.comp fst)
  have f7 : Primrec fun q : (((((α × List Edge) × List Edge) × List Edge) × List Edge) × ℕ) × ℕ => q.1.1.1.1.1.1 :=
    f5.comp (fst.comp fst)
  refine any (ht hQ) (any ((ht hQ).comp fst) (band (band ?_ ?_) (bnot ?_)))
  · exact completesB (hQ.comp f2) ((hb hQ).comp f2) (snd.comp fst) snd
  · exact all (hr.comp f2) (all (hr.comp (f2.comp fst)) (all (optionToList.comp (distB (hQ.comp f4)
      ((hb hQ).comp f4) (snd.comp (fst.comp (fst.comp fst))) (snd.comp (fst.comp fst)) (snd.comp fst) snd))
      (le snd (hn.comp (f4.comp fst)))))
  · refine any ((ht hP).comp f2) (any ((ht hP).comp (f2.comp fst)) (band ?_ ?_))
    · exact completesB (hP.comp f5) ((hb hP).comp f5) (snd.comp fst) snd
    · refine all (hr.comp f5) (all (hr.comp (f5.comp fst)) (isEq ?_ ?_))
      · exact distB (hP.comp f7) ((hb hP).comp f7) (snd.comp (fst.comp (fst.comp fst))) (snd.comp (fst.comp fst))
          (snd.comp fst) snd
      · exact distB (hQ.comp f7) ((hb hQ).comp f7) (snd.comp (fst.comp (fst.comp (fst.comp (fst.comp fst)))))
          (snd.comp (fst.comp (fst.comp (fst.comp fst)))) (snd.comp fst) snd

private theorem prim_coarseningB {t : α → List Edge} (hP : Primrec P) (hQ : Primrec Q) (ht : Primrec t) :
    Primrec fun a => coarseningB (P a) (Q a) fun w => ((t a).lookup w).getD 0 := by
  have hc {β : Type} [Primcodable β] {f : β → α} {x : β → ℕ} (hf : Primrec f) (hx : Primrec x) :
      Primrec fun b => ((t (f b)).lookup (x b)).getD 0 :=
    option_getD.comp (listLookup.comp hx (ht.comp hf)) (const 0)
  have hm {β : Type} [Primcodable β] {f : β → α} {x : β → Option ℕ} (hf : Primrec f) (hx : Primrec x) :
      Primrec fun b => (x b).map fun w => ((t (f b)).lookup w).getD 0 := option_map hx (hc (hf.comp fst) snd)
  have hopt {β : Type} [Primcodable β] {R : β → Pres} {f : β → Option ℕ → Bool} (hR : Primrec R)
      (hf : Primrec fun q : β × Option ℕ => f q.1 q.2) : Primrec fun b => optsAll (R b) (f b) :=
    band (hf.comp (Primrec.id.pair (const none))) (all (holders hR) (hf.comp (fst.pair (psome snd))))
  refine band (band (band (band ?_ ?_) ?_) ?_) ?_
  · exact all (holders hP) (band (isHolder (hQ.comp fst) (hc fst snd)) (bor (bnot (isPoint (hQ.comp fst) (hc fst snd)))
      (band (isPoint (hP.comp fst) snd) (isEq (hc fst snd) snd))))
  · exact all (holders hP) (all (refs (hQ.comp fst)) (isEq
      (mem_nat snd (ups (hQ.comp (fst.comp fst)) (hc (fst.comp fst) (snd.comp fst))))
      (mem_nat snd (ups (hP.comp (fst.comp fst)) (snd.comp fst)))))
  · exact all (refs hQ) (bor (mem_nat snd (unsettled (hQ.comp fst))) (band (mem_nat snd (refs (hP.comp fst)))
      (bnot (mem_nat snd (unsettled (hP.comp fst))))))
  · exact hopt hP (hopt (hP.comp fst) (bor (bnot (lic (hP.comp (fst.comp fst)) (snd.comp fst) snd))
      (lic (hQ.comp (fst.comp fst)) (hm (fst.comp fst) (snd.comp fst)) (hm (fst.comp fst) snd))))
  · exact all (known hQ) (band (band (mem_edge snd (known (hP.comp fst))) (mem_nat (fst.comp snd) (refs (hQ.comp fst))))
      (mem_nat (snd.comp snd) (refs (hQ.comp fst))))

end

private theorem lookup_eq_some {a b : ℕ} {l : List Edge} (h : (a, b) ∈ l) (hu : ∀ c, (a, c) ∈ l → c = b) :
    l.lookup a = some b := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    obtain ⟨u, v⟩ := p
    by_cases hua : a = u
    · subst hua; simp [hu v (by simp)]
    · have : (a, b) ∈ l := by simpa [hua] using h
      simpa [List.lookup_cons, beq_false_of_ne hua] using ih this fun c hc => hu c (by simp [hc])

private theorem lookup_filter (f : ℕ → Option ℕ) {L : List Edge} {a : ℕ} (h : ∀ b, f a = some b → (a, b) ∈ L) :
    (L.filter fun p => f p.1 == some p.2).lookup a = f a := by
  cases hf : f a with
  | none => rw [List.lookup_eq_none_iff]; rintro ⟨u, v⟩ hp; rw [bne_iff_ne]; rintro rfl; simp [hf] at hp
  | some b => exact lookup_eq_some (by simp [h b hf, hf]) fun c hc => by simp_all

private theorem exists_tab {N : ℕ} (o : Fin N → Option (Fin N)) (e : Fin N → Fin N → Bool) :
    ∃ o' ∈ tables (List.range N) (List.range N), ∃ e' ∈ tables (List.range N) (List.range N),
      tab N o' e' = finComp N o e := by
  refine ⟨_, List.mem_sublists'.2 (List.filter_sublist (p := fun p => (finComp N o e).owner p.1 == some p.2)),
    (finComp N o e).E, List.mem_sublists'.2 ?_, ?_⟩
  · have h : List.range N ×ˢ List.range N = (List.finRange N ×ˢ List.finRange N).map fun p => (↑p.1, ↑p.2) := by
      simp only [← List.map_coe_finRange_eq_range, SProd.sprod, List.product, List.map_flatMap, List.flatMap_map,
        List.map_map, Function.comp_def]
    rw [h]
    exact List.filter_sublist.map _
  · simp only [tab, finComp]
    congr 1
    funext a
    refine lookup_filter (fun a => if h : a < N then (o ⟨a, h⟩).map (↑) else none) fun b hb => ?_
    split at hb
    · rename_i h
      obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.1 hb
      exact List.pair_mem_product.2 ⟨List.mem_range.2 h, List.mem_range.2 c.2⟩
    · cases hb

theorem refutedB_iff {P Pc : Pres} {n : ℕ} : refutedB P Pc n = true ↔ Refuted P Pc n := by
  simp only [refutedB, List.any_eq_true, Bool.and_eq_true, List.all_eq_true, Option.mem_toList, decide_eq_true_eq,
    Bool.not_eq_true', ← Bool.not_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨o, -, e, -, ⟨hc, hn⟩, h⟩
    have hG := (Pc.completesB_iff _).1 hc
    refine refuted_of_completes hG (fun x hx y hy d hd => hn x hx y hy d ((distB_eq hG x y).trans hd)) fun H hH => ?_
    by_contra! hne
    obtain ⟨o', e', hc', h'⟩ := (realizes_iff Pc.refs _ n hn).1
      ⟨H, hH, fun x hx y hy => (hne x hx y hy).trans (distB_eq hG x y).symm⟩
    obtain ⟨o'', ho, e'', he, heq⟩ := exists_tab o' e'
    exact h ⟨o'', ho, e'', he, heq ▸ hc', heq ▸ h'⟩
  · rintro ⟨o, e, hc, hn, h⟩
    obtain ⟨o', ho, e', he, heq⟩ := exists_tab o e
    refine ⟨o', ho, e', he, heq ▸ ⟨hc, hn⟩, ?_⟩
    rintro ⟨o'', -, e'', -, hc', h'⟩
    have hH := (P.completesB_iff _).1 hc'
    exact h ((realizes_iff Pc.refs _ n hn).1 ⟨_, hH, fun x hx y hy => by
      rw [← distB_eq hH, h' x hx y hy, heq]⟩)

private theorem coarseningB_cmap {P Pc : Pres} (K : Coarsening P Pc) : coarseningB P Pc K.cmap = true := by
  simp only [coarseningB, Bool.and_eq_true, List.all_eq_true, optsAll_iff, P.mem_holders]
  refine ⟨⟨⟨⟨fun w hw => ⟨(K.holder w hw).1, ?_⟩, fun w hw x hx => ?_⟩, fun x hx => ?_⟩, fun oa ha oc hc => ?_⟩,
    fun f hf => ?_⟩
  · have := (K.holder w hw).2
    cases h : Pc.isPoint (K.cmap w)
    · rfl
    · simp [this h]
  · simp [K.ups w hw x hx]
  · have := K.pres x hx
    by_cases h : x ∈ Pc.unsettled <;> simp_all
  · have := K.lic oa oc ha hc
    cases h : P.lic oa oc <;> simp_all
  · have := K.kn f hf
    simp_all

private def recmap {P Pc : Pres} (K : Coarsening P Pc) (f : ℕ → ℕ) (hf : ∀ w, P.isHolder w = true → f w = K.cmap w) :
    Coarsening P Pc where
  cmap := f
  holder w hw := by rw [hf w hw]; exact K.holder w hw
  ups w hw := by rw [hf w hw]; exact K.ups w hw
  pres := K.pres
  lic oa oc ha hc := by
    have h (o : Option ℕ) (ho : HolderOpt P o) : o.map f = o.map K.cmap := by
      cases o with
      | none => rfl
      | some w => rw [Option.map_some, Option.map_some, hf w (ho w rfl)]
    rw [h oa ha, h oc hc]
    exact K.lic oa oc ha hc
  kn := K.kn

/-- The test for the existence of a coarsening. -/
def coarsensB (P Pc : Pres) : Bool :=
  (tables P.refs Pc.refs).any fun t => coarseningB P Pc fun w => (t.lookup w).getD 0

theorem coarsensB_iff {P Pc : Pres} : coarsensB P Pc = true ↔ Nonempty (Coarsening P Pc) := by
  rw [coarsensB, List.any_eq_true]
  refine ⟨fun ⟨_, _, h⟩ => ⟨Coarsening.ofCheck _ h⟩, fun ⟨K⟩ => ⟨_, List.mem_sublists'.2 (List.filter_sublist
    (p := fun p => some (K.cmap p.1) == some p.2)), coarseningB_cmap (recmap K _ fun w hw => ?_)⟩⟩
  rw [lookup_filter (fun w => some (K.cmap w)) (by
    rintro _ ⟨⟩
    exact List.pair_mem_product.2 ⟨P.mem_refs_of_isHolder hw, Pc.mem_refs_of_isHolder (K.holder w hw).1⟩)]

/-! ## The presentations of bounded size -/

/-- The lists of length at most `k` over `A`. -/
def listsUpTo {β : Type} (A : List β) (k : ℕ) : List (List β) :=
  k.rec [[]] fun _ L => [] :: A.flatMap fun a => L.map (List.cons a)

theorem mem_listsUpTo {β : Type} {A : List β} : ∀ {k : ℕ} {l : List β}, l.length ≤ k → (∀ a ∈ l, a ∈ A) →
    l ∈ listsUpTo A k
  | 0, l, h, _ => by simp [listsUpTo, List.length_eq_zero_iff.1 (Nat.le_zero.1 h)]
  | k + 1, [], _, _ => List.mem_cons_self
  | k + 1, a :: l, h, hA => List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨a, hA a (by simp), List.mem_map_of_mem
      (mem_listsUpTo (Nat.le_of_succ_le_succ h) fun b hb => hA b (by simp [hb]))⟩)

/-- Finitely many presentations, among them all of size at most `s`. -/
def presUpTo (s : ℕ) : List Pres :=
  let A := listsUpTo (List.range (s + 1)) s
  let B := listsUpTo (List.range (s + 1) ×ˢ List.range (s + 1)) s
  (A ×ˢ B ×ˢ A ×ˢ A ×ˢ A ×ˢ B ×ˢ B ×ˢ B).map fields.symm

private theorem size_list {β : Type} [SizeOf β] (l : List β) : l.length ≤ sizeOf l ∧ ∀ a ∈ l, sizeOf a ≤ sizeOf l :=
  ⟨by induction l with
    | nil => simp
    | cons a l ih => simp only [List.length_cons, List.cons.sizeOf_spec]; omega,
  fun _ h => (List.sizeOf_lt_of_mem h).le⟩

theorem mem_presUpTo {P : Pres} {s : ℕ} (h : sizeOf P ≤ s) : P ∈ presUpTo s := by
  have hA (l : List ℕ) (hl : sizeOf l ≤ s) : l ∈ listsUpTo (List.range (s + 1)) s :=
    mem_listsUpTo ((size_list l).1.trans hl) fun a ha => List.mem_range.2
      (Nat.lt_succ_of_le (((size_list l).2 a ha).trans hl))
  have hB (l : List Edge) (hl : sizeOf l ≤ s) : l ∈ listsUpTo (List.range (s + 1) ×ˢ List.range (s + 1)) s := by
    refine mem_listsUpTo ((size_list l).1.trans hl) fun ⟨a, b⟩ ha => ?_
    have := ((size_list l).2 _ ha).trans hl
    simp only [Prod.mk.sizeOf_spec, sizeOf_nat] at this
    exact List.pair_mem_product.2 ⟨List.mem_range.2 (by omega), List.mem_range.2 (by omega)⟩
  obtain ⟨a, b, c, d, e, f, g, i⟩ := P
  simp only [Pres.mk.sizeOf_spec] at h
  refine List.mem_map.2 ⟨(a, b, c, d, e, f, g, i), ?_, rfl⟩
  repeat' refine List.pair_mem_product.2 ⟨?_, ?_⟩
  all_goals first | exact hA _ (by omega) | exact hB _ (by omega)

section

open Primrec

private theorem prim_listsUpTo {β : Type} [Primcodable β] {f : ℕ → List β} (hf : Primrec f) :
    Primrec fun s => listsUpTo (f s) s :=
  nat_rec' (f := fun s => s) (g := fun _ => [[]]) (h := fun s q => [] :: (f s).flatMap fun a => q.2.map (List.cons a))
    Primrec.id (const _) (list_cons.comp (const []) (list_flatMap (hf.comp fst) (list_map (snd.comp (snd.comp fst))
      (list_cons.comp (snd.comp fst) snd).to₂)))

private theorem prim_presUpTo : Primrec presUpTo := by
  have hr : Primrec fun s => List.range (s + 1) := list_range.comp succ
  have hA := prim_listsUpTo hr
  have hB := prim_listsUpTo (prod hr hr)
  exact list_map (prod hA (prod hB (prod hA (prod hA (prod hA (prod hB (prod hB hB)))))))
    (of_equiv_symm.comp snd)

private theorem prim_size : Primrec fun P : Pres => sizeOf P := by
  have hn (l : List ℕ) : sizeOf l = l.sum + l.length + 1 := by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.cons.sizeOf_spec, sizeOf_nat, ih, List.sum_cons, List.length_cons]; omega
  have he (l : List Edge) : sizeOf l = (l.map fun p => 1 + p.1 + p.2).sum + l.length + 1 := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      obtain ⟨u, v⟩ := a
      simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec, sizeOf_nat, ih, List.map_cons, List.sum_cons,
        List.length_cons]
      omega
  have pn {f : Pres → List ℕ} (hf : Primrec f) : Primrec fun P => sizeOf (f P) :=
    (succ.comp (nat_add.comp (list_sum hf) (list_length.comp hf))).of_eq fun P => (hn _).symm
  have pe {f : Pres → List Edge} (hf : Primrec f) : Primrec fun P => sizeOf (f P) :=
    (succ.comp (nat_add.comp (list_sum (list_map hf (g := fun _ p => 1 + p.1 + p.2)
      (nat_add.comp (nat_add.comp (const 1) (fst.comp snd)) (snd.comp snd)))) (list_length.comp hf))).of_eq
      fun P => (he _).symm
  have h := Primrec.id (α := Pres)
  exact (nat_add.comp (nat_add.comp (nat_add.comp (nat_add.comp (nat_add.comp (nat_add.comp (nat_add.comp
    (nat_add.comp (const 1) (pn (refs h))) (pe (parent h))) (pn (openI h))) (pn (closedB h))) (pn (unsettled h)))
    (pe (known h))) (pe (possible h))) (pe (excluded h))).of_eq fun P => by cases P; rfl

end

/-! ## Decidability -/

private theorem exists_computable {α : Type} [Primcodable α] {q : α × ℕ → Prop} (hq : ComputablePred q)
    (h : ∀ a, ∃ n, q (a, n)) : ∃ g : α → ℕ, Computable g ∧ ∀ a, q (a, g a) := by
  classical
  have hd (a : α) : (Nat.rfind fun n => Part.some (decide (q (a, n)))).Dom :=
    Nat.rfind_dom.2 ⟨(h a).choose, by simpa using (h a).choose_spec, fun _ => trivial⟩
  refine ⟨fun a => (Nat.rfind fun n => Part.some (decide (q (a, n)))).get (hd a),
    (Partrec.rfind hq.decide.partrec.to₂).of_eq_tot fun a => Part.get_mem _, fun a => ?_⟩
  simpa using Nat.rfind_spec (Part.get_mem (hd a))

private theorem computablePred_bool {α : Type} [Primcodable α] {f : α → Bool} (hf : Computable f) :
    ComputablePred fun a => f a = true := Computable.computablePred (by simpa using hf)

private theorem computablePred_or {α : Type} [Primcodable α] {p q : α → Prop} (hp : ComputablePred p)
    (hq : ComputablePred q) : ComputablePred fun a => p a ∨ q a :=
  let ⟨_, hp⟩ := hp
  let ⟨_, hq⟩ := hq
  (computablePred_bool (Primrec.or.to_comp.comp hp hq)).of_eq fun a => by simp

/-- A total of `g` over a list. -/
private def total {α : Type} [Inhabited α] (g : α → ℕ) (l : List α) : ℕ :=
  l.length.rec 0 fun i m => m + g (l.getD i default)

private theorem le_total {α : Type} [Inhabited α] (g : α → ℕ) {l : List α} {a : α} (h : a ∈ l) : g a ≤ total g l := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  have (k : ℕ) (hk : i < k) : g l[i] ≤ k.rec 0 fun i m => m + g (l.getD i default) := by
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
      · exact (ih h).trans (Nat.le_add_right _ _)
      · simp [hi]
  exact this _ hi

private theorem computable_total {α : Type} [Primcodable α] [Inhabited α] {g : α → ℕ} (hg : Computable g) :
    Computable (total g) :=
  Computable.nat_rec Primrec.list_length.to_comp (.const 0) (Primrec.nat_add.to_comp.comp
    (Computable.snd.comp .snd) (hg.comp ((Primrec.list_getD default).to_comp.comp .fst
      (Computable.fst.comp .snd)))).to₂

theorem jointConservative_congr {P Pc : Pres} (hs : Pc.struct = true) (K K' : Coarsening P Pc) :
    JointConservative K ↔ JointConservative K' :=
  (jointConservative_iff_profile K hs).trans (jointConservative_iff_profile K' hs).symm

theorem computable_jointConservative_iff :
    ComputablePred (fun x : Pres × Pres => x.2.struct = true ∧ ∃ K : Coarsening x.1 x.2, JointConservative K) ↔
      ∃ b : ℕ → ℕ, Computable b ∧ ∀ (P Pc : Pres) (K : Coarsening P Pc), Pc.struct = true → ¬ JointConservative K →
        ∃ n ≤ b (sizeOf P + sizeOf Pc), Refuted P Pc n := by
  have hR : Primrec fun x : (Pres × Pres) × ℕ => refutedB x.1.1 x.1.2 x.2 :=
    prim_refutedB (Primrec.fst.comp .fst) (Primrec.snd.comp .fst) .snd
  have hD : Primrec fun x : Pres × Pres => x.2.struct && coarsensB x.1 x.2 :=
    band (struct .snd) (any (prim_tables (refs .fst) (refs .snd))
      (prim_coarseningB (Primrec.fst.comp .fst) (Primrec.snd.comp .fst) .snd))
  constructor
  · intro h
    have hc : ComputablePred fun x : (Pres × Pres) × ℕ => refutedB x.1.1 x.1.2 x.2 = true ∨
        ¬ (x.1.2.struct && coarsensB x.1.1 x.1.2) = true ∨
        (x.1.2.struct = true ∧ ∃ K : Coarsening x.1.1 x.1.2, JointConservative K) :=
      computablePred_or (computablePred_bool hR.to_comp)
        (computablePred_or (computablePred_bool (hD.comp .fst).to_comp).not
          (let ⟨_, h⟩ := h; ⟨inferInstance, h.comp .fst⟩))
    obtain ⟨g, hg, hq⟩ := exists_computable hc fun x => by
      by_cases hd : (x.2.struct && coarsensB x.1 x.2) = true
      · obtain ⟨hs, hK⟩ := Bool.and_eq_true_iff.1 hd
        obtain ⟨K⟩ := coarsensB_iff.1 hK
        by_cases hJ : JointConservative K
        · exact ⟨0, .inr (.inr ⟨hs, K, hJ⟩)⟩
        · obtain ⟨n, hn⟩ := (not_jointConservative_iff K hs).1 hJ
          exact ⟨n, .inl (refutedB_iff.2 hn)⟩
      · exact ⟨0, .inr (.inl hd)⟩
    refine ⟨fun s => total g (presUpTo s ×ˢ presUpTo s), (computable_total hg).comp
      (prod prim_presUpTo prim_presUpTo).to_comp, fun P Pc K hs hJ => ⟨g (P, Pc), le_total g
        (List.pair_mem_product.2 ⟨mem_presUpTo (Nat.le_add_right _ _), mem_presUpTo (Nat.le_add_left _ _)⟩), ?_⟩⟩
    rcases hq (P, Pc) with h | h | ⟨-, K', h⟩
    · exact refutedB_iff.1 h
    · exact absurd (Bool.and_eq_true_iff.2 ⟨hs, coarsensB_iff.2 ⟨K⟩⟩) h
    · exact absurd ((jointConservative_congr hs K' K).1 h) hJ
  · rintro ⟨b, hb, h⟩
    have hU : Primrec fun x : (Pres × Pres) × ℕ => (List.range (x.2 + 1)).any (refutedB x.1.1 x.1.2) :=
      any (Primrec.list_range.comp (Primrec.succ.comp .snd)) (hR.comp
        (g := fun q : ((Pres × Pres) × ℕ) × ℕ => (q.1.1, q.2)) ((Primrec.fst.comp .fst).pair .snd))
    have hz : Primrec fun x : Pres × Pres => sizeOf x.1 + sizeOf x.2 :=
      Primrec.nat_add.comp (prim_size.comp Primrec.fst) (prim_size.comp Primrec.snd)
    have hv : Computable fun x : Pres × Pres =>
        (List.range (b (sizeOf x.1 + sizeOf x.2) + 1)).any (refutedB x.1 x.2) :=
      Computable.comp (f := fun x : (Pres × Pres) × ℕ => (List.range (x.2 + 1)).any (refutedB x.1.1 x.1.2))
        (g := fun x => (x, b (sizeOf x.1 + sizeOf x.2))) hU.to_comp (Computable.id.pair (hb.comp hz.to_comp))
    have hc : Computable fun x : Pres × Pres => (x.2.struct && coarsensB x.1 x.2) &&
        !(List.range (b (sizeOf x.1 + sizeOf x.2) + 1)).any (refutedB x.1 x.2) :=
      Primrec.and.to_comp.comp hD.to_comp (Primrec.not.to_comp.comp hv)
    refine (computablePred_bool hc).of_eq fun ⟨P, Pc⟩ => ?_
    simp only [Bool.and_eq_true, coarsensB_iff, Bool.not_eq_true', ← Bool.not_eq_true, List.any_eq_true,
      List.mem_range, refutedB_iff, and_assoc]
    refine and_congr_right fun hs => ⟨fun ⟨⟨K⟩, hn⟩ => ⟨K, ?_⟩, fun ⟨K, hJ⟩ => ⟨⟨K⟩, ?_⟩⟩
    · by_contra hJ
      obtain ⟨n, hn', hr⟩ := h P Pc K hs hJ
      exact hn ⟨n, Nat.lt_succ_of_le hn', hr⟩
    · rintro ⟨n, -, hr⟩
      exact (not_jointConservative_iff K hs).2 ⟨n, hr⟩ hJ

theorem computable_jointConservative_of_refutation_bounded (h : refutation_bounded.statement) :
    ComputablePred fun x : Pres × Pres => x.2.struct = true ∧ ∃ K : Coarsening x.1 x.2, JointConservative K :=
  computable_jointConservative_iff.2 (exists_stage_bound h)

end Cascade.Organization.Redescription.Decidability
