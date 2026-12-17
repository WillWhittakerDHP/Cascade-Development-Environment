import Form.Witness
import Form.LeafClaim
import RECOVERIES.RelevancePilot.HistoricalCounting

open BookIIAttachment (LVal)


/-! RR-05, current-foundation comparison. Historical source: November 28 OrgLaws
return SHA-256 ac1bcd7612b20d1799ab120836e575b0f1958f6adba0ce54f9d4849016cb86dc,
BookIIQ/{Lang,Compile,Grain,Split}. In namespace OrgLawsRecovery the LF/QF
datatypes, satisfaction and names, field, presentations, relabelling proofs and
parts of the leaf split below are reproduced from these modules. Fresh-number
bound from the Integrated return's BookIIInt/RivalBasic. Proofs under the new construction
heading and the native comparison are the retrospective contribution.
This file uses the adopted Form structures on 1.0.1, not the original build. -/

namespace OrgLawsRecovery
open Form Form.Pres

inductive LF where
  | tt
  | ff
  | feat (a : Nat)
  | under (y : Nat)
  | inFrom (s : Nat)
  | not (p : LF)
  | and (p q : LF)
  | or (p q : LF)
  deriving DecidableEq, Repr

namespace LF

/-- Meaning at portion `ℓ` of situation `(G, w)`. -/
def holds (P : Pres) (G : Comp) (w : LVal) (ℓ : Nat) : LF → Prop
  | tt => True
  | ff => False
  | feat a => w a ℓ = true
  | under y => P.den G y ℓ
  | inFrom s => ∃ f ∈ G.E, P.den G s f.1 ∧ f.2 = ℓ
  | not p => ¬ holds P G w ℓ p
  | and p q => holds P G w ℓ p ∧ holds P G w ℓ q
  | or p q => holds P G w ℓ p ∨ holds P G w ℓ q

def names : LF → List Nat
  | under y => [y]
  | inFrom s => [s]
  | not p => names p
  | and p q => names p ++ names q
  | or p q => names p ++ names q
  | _ => []

end LF

inductive QF where
  | tt
  | ff
  | route (S T : List Nat) (ℓ : Nat)
  | ex (x : Nat)
  | exs (x : Nat) (ψ : LF)
  | alls (x : Nat) (ψ : LF)
  | not (p : QF)
  | and (p q : QF)
  | or (p q : QF)
  deriving DecidableEq, Repr

namespace QF

/-- **The independent meaning** of a claim in one situation.  Nothing here is a procedure. -/
def holds (P : Pres) (G : Comp) (w : LVal) : QF → Prop
  | tt => True
  | ff => False
  | route S T ℓ => P.Ans G S T ℓ
  | ex x => P.Exists G x
  | exs x ψ => ∃ ℓ ∈ G.leaves, P.den G x ℓ ∧ ψ.holds P G w ℓ
  | alls x ψ => ∀ ℓ ∈ G.leaves, P.den G x ℓ → ψ.holds P G w ℓ
  | not p => ¬ holds P G w p
  | and p q => holds P G w p ∧ holds P G w q
  | or p q => holds P G w p ∨ holds P G w q

def names : QF → List Nat
  | route S T _ => S ++ T
  | ex x => [x]
  | exs x ψ => x :: ψ.names
  | alls x ψ => x :: ψ.names
  | not p => names p
  | and p q => names p ++ names q
  | or p q => names p ++ names q
  | _ => []

end QF

def qField (P : Pres) (φ ψ : QF) : Set Bool :=
  {b | ∃ G w, P.Completes G ∧ φ.holds P G w ∧ (ψ.holds P G w ↔ b = true)}
def relabel (κ : Nat → Nat) (G : Comp) : Comp := ⟨G.leaves, fun b => (G.owner b).map κ, G.E⟩

section Relabel
variable {Pf Pc : Pres} {κ : Nat → Nat} {G : Comp}

/-- Decidable conditions under which relabelling sends `Pf`-completions to `Pc`-completions. -/
structure RelabelOK (Pf Pc : Pres) (κ : Nat → Nat) (V : List Nat) : Prop where
  hold : ∀ o ∈ Pf.holders, Pc.isHolder (κ o) = true
  point : ∀ o ∈ Pf.holders, Pc.isPoint (κ o) = true → κ o = o ∧ Pf.isPoint o = true
  ups : ∀ o ∈ Pf.holders, ∀ x ∈ V, (x ∈ Pc.ups (κ o) ↔ x ∈ Pf.ups o)
  refs : ∀ x ∈ Pc.refs, x ∉ Pc.unsettled → x ∈ V ∧ x ∈ Pf.refs ∧ x ∉ Pf.unsettled
  known : ∀ e ∈ Pc.known, e ∈ Pf.known ∧ e.1 ∈ V ∧ e.2 ∈ V
  closedB : Pc.closedB = []
  excluded : Pc.excluded = []

/-- Book-keeping: the boolean check of `RelabelOK` on the holders and referents. -/
def relabelB (Pf Pc : Pres) (κ : Nat → Nat) (V : List Nat) : Bool :=
  Pf.holders.all (fun o => Pc.isHolder (κ o) && (!Pc.isPoint (κ o) || (κ o == o && Pf.isPoint o)) &&
    V.all (fun x => decide (x ∈ Pc.ups (κ o)) == decide (x ∈ Pf.ups o))) &&
  Pc.refs.all (fun x => decide (x ∈ Pc.unsettled) || (decide (x ∈ V) && decide (x ∈ Pf.refs) && !decide (x ∈ Pf.unsettled))) &&
  Pc.known.all (fun e => decide (e ∈ Pf.known) && decide (e.1 ∈ V) && decide (e.2 ∈ V)) &&
  Pc.closedB.isEmpty && Pc.excluded.isEmpty

theorem relabelOK_of {V : List Nat} (h : relabelB Pf Pc κ V = true) : RelabelOK Pf Pc κ V := by
  simp only [relabelB, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    beq_iff_eq, decide_eq_true_eq, List.isEmpty_iff, decide_eq_decide] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨fun o ho => (h1 o ho).1.1, fun o ho hp => ?_, fun o ho x hx => (h1 o ho).2 x hx,
    fun x hx hu => ?_, fun e he => ⟨(h3 e he).1.1, (h3 e he).1.2, (h3 e he).2⟩, h4, h5⟩
  · rcases (h1 o ho).1.2 with h | h
    · rw [hp] at h; cases h
    · exact ⟨h.1, h.2⟩
  · rcases h2 x hx with h | h
    · exact absurd h hu
    · exact ⟨h.1.1, h.1.2, by simpa using h.2⟩

theorem lic_trivial (hc : Pc.closedB = []) (hx : Pc.excluded = []) (oa oc : Option Nat) :
    Pc.lic oa oc = true := by
  simp [Pres.lic, Pres.excl, hc, hx]

theorem relabel_den {V : List Nat} (ok : RelabelOK Pf Pc κ V) (hG : Pf.Completes G) {x a : Nat} (hx : x ∈ V)
    (ha : a ∈ G.leaves) : Pc.den (relabel κ G) x a ↔ Pf.den G x a := by
  simp only [den, relabel]
  constructor
  · rintro ⟨o', ho', hxo'⟩
    cases ho : G.owner a with
    | none => rw [ho] at ho'; cases ho'
    | some o =>
      rw [ho, Option.map_some, Option.some.injEq] at ho'; subst ho'
      exact ⟨o, rfl, (ok.ups o ((Pf.mem_holders).2 (hG.own a ha o ho).1) x hx).1 hxo'⟩
  · rintro ⟨o, ho, hxo⟩
    exact ⟨κ o, by rw [ho]; rfl, (ok.ups o ((Pf.mem_holders).2 (hG.own a ha o ho).1) x hx).2 hxo⟩

theorem relabel_completes {V : List Nat} (ok : RelabelOK Pf Pc κ V) (hG : Pf.Completes G) :
    Pc.Completes (relabel κ G) where
  edges := hG.edges
  own a ha o' ho' := by
    simp only [relabel] at ho' ha
    cases ho : G.owner a with
    | none => rw [ho] at ho'; cases ho'
    | some o =>
      rw [ho, Option.map_some, Option.some.injEq] at ho'; subst ho'
      have hh := (Pf.mem_holders).2 (hG.own a ha o ho).1
      refine ⟨ok.hold o hh, fun hp => ?_⟩
      obtain ⟨e, hpf⟩ := ok.point o hh hp
      rw [e]; exact (hG.own a ha o ho).2 hpf
  pres x hx hm := by
    obtain ⟨hV, hx', hm'⟩ := ok.refs x hx hm
    obtain ⟨a, ha, hd⟩ := hG.pres x hx' hm'
    exact ⟨a, ha, (relabel_den ok hG hV ha).2 hd⟩
  lic e _ := lic_trivial ok.closedB ok.excluded _ _
  kn e he := by
    obtain ⟨he', h1, h2⟩ := ok.known e he
    obtain ⟨f, hf, d1, d2⟩ := hG.kn e he'
    obtain ⟨l1, l2⟩ := hG.edges f hf
    exact ⟨f, hf, (relabel_den ok hG h1 l1).2 d1, (relabel_den ok hG h2 l2).2 d2⟩

end Relabel

section RelabelHolds
variable {Pf Pc : Pres} {κ : Nat → Nat} {G : Comp} {V : List Nat} {w : LVal}

theorem relabel_lf (ok : RelabelOK Pf Pc κ V) (hG : Pf.Completes G) {ℓ : Nat} (hℓ : ℓ ∈ G.leaves) :
    ∀ ψ : LF, (∀ x ∈ ψ.names, x ∈ V) → (ψ.holds Pc (relabel κ G) w ℓ ↔ ψ.holds Pf G w ℓ)
  | .tt, _ => Iff.rfl
  | .ff, _ => Iff.rfl
  | .feat _, _ => Iff.rfl
  | .under y, hn => relabel_den ok hG (hn y (by simp [LF.names])) hℓ
  | .inFrom s, hn => by
    simp only [LF.holds]
    show (∃ f ∈ G.E, _) ↔ ∃ f ∈ G.E, _
    exact exists_congr fun f => and_congr_right fun hf => and_congr_left fun _ =>
      relabel_den ok hG (hn s (by simp [LF.names])) (hG.edges f hf).1
  | .not p, hn => by simp only [LF.holds]; rw [relabel_lf ok hG hℓ p (by simpa [LF.names] using hn)]
  | .and p q, hn => by
    simp only [LF.holds]
    rw [relabel_lf ok hG hℓ p (fun x hx => hn x (by simp [LF.names, hx])),
      relabel_lf ok hG hℓ q (fun x hx => hn x (by simp [LF.names, hx]))]
  | .or p q, hn => by
    simp only [LF.holds]
    rw [relabel_lf ok hG hℓ p (fun x hx => hn x (by simp [LF.names, hx])),
      relabel_lf ok hG hℓ q (fun x hx => hn x (by simp [LF.names, hx]))]

/-- **Re-description preserves every claim in the shared vocabulary** — existential, universal,
route and incidence alike. -/
theorem relabel_holds (ok : RelabelOK Pf Pc κ V) (hG : Pf.Completes G) :
    ∀ φ : QF, (∀ x ∈ φ.names, x ∈ V) → (φ.holds Pc (relabel κ G) w ↔ φ.holds Pf G w)
  | .tt, _ => Iff.rfl
  | .ff, _ => Iff.rfl
  | .route S T ℓ, hn => by
    simp only [QF.holds, Ans]
    show RouteP G.E _ _ ℓ ↔ RouteP G.E _ _ ℓ
    exact RouteP.congr_on (L := G.leaves) hG.edges
      (fun a ha => exists_congr fun x => and_congr_right fun hx =>
        relabel_den ok hG (hn x (by simp [QF.names, hx])) ha)
      (fun a ha => exists_congr fun x => and_congr_right fun hx =>
        relabel_den ok hG (hn x (by simp [QF.names, hx])) ha)
  | .ex x, hn => by
    simp only [QF.holds, Pres.Exists]
    exact exists_congr fun a => and_congr_right fun ha =>
      relabel_den ok hG (hn x (by simp [QF.names])) ha
  | .exs x ψ, hn => by
    simp only [QF.holds]
    exact exists_congr fun a => and_congr_right fun ha => and_congr
      (relabel_den ok hG (hn x (by simp [QF.names])) ha)
      (relabel_lf ok hG ha ψ (fun y hy => hn y (by simp [QF.names, hy])))
  | .alls x ψ, hn => by
    simp only [QF.holds]
    exact forall_congr' fun a => forall_congr' fun ha => imp_congr
      (relabel_den ok hG (hn x (by simp [QF.names])) ha)
      (relabel_lf ok hG ha ψ (fun y hy => hn y (by simp [QF.names, hy])))
  | .not p, hn => by simp only [QF.holds]; rw [relabel_holds ok hG p (by simpa [QF.names] using hn)]
  | .and p q, hn => by
    simp only [QF.holds]
    rw [relabel_holds ok hG p (fun x hx => hn x (by simp [QF.names, hx])),
      relabel_holds ok hG q (fun x hx => hn x (by simp [QF.names, hx]))]
  | .or p q, hn => by
    simp only [QF.holds]
    rw [relabel_holds ok hG p (fun x hx => hn x (by simp [QF.names, hx])),
      relabel_holds ok hG q (fun x hx => hn x (by simp [QF.names, hx]))]

end RelabelHolds

def P0 : Pres := ⟨[1, 2, 3], [(3, 2)], [2, 3], [], [], [(1, 2)], [], []⟩
def P1 : Pres := ⟨[1, 2, 3, 4, 5], [(3, 2), (4, 3), (5, 3)], [2, 3, 4, 5], [], [], [(1, 2)], [], []⟩
def V0 : List Nat := [1, 2, 3]
def k10 : Nat → Nat := fun o => if o = 4 ∨ o = 5 then 3 else o

theorem le_foldr_max' {x : Nat} : ∀ {l : List Nat}, x ∈ l → x ≤ l.foldr max 0
  | [], h => by simp at h
  | y :: l, h => by
    simp only [List.mem_cons] at h
    simp only [List.foldr_cons]
    rcases h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (le_foldr_max' h) (le_max_right _ _)
def base (P : Pres) (G : Comp) : Nat := (G.leaves ++ P.refs).foldr max 0 + 1

theorem lt_base_leaf {P : Pres} {G : Comp} {a : Nat} (h : a ∈ G.leaves) : a < base P G := by
  have := le_foldr_max' (List.mem_append_left P.refs h); unfold base; omega
section SplitConstruction
variable {Gc : Comp} {wc : LVal} {L0 : Nat} {hom : List Nat}

/-- The two fine portions split off the coarse portion `L0` of `C`. -/
def n1 (Gc : Comp) : Nat := base P0 Gc
def n2 (Gc : Comp) : Nat := base P0 Gc + 1

def splitC (Gc : Comp) : Comp :=
  ⟨Gc.leaves ++ [n1 Gc, n2 Gc],
    fun b => if b = n1 Gc then some 4 else if b = n2 Gc then some 5 else Gc.owner b, Gc.E⟩

def splitρ (Gc : Comp) (L0 : Nat) : Nat → Nat := fun b => if b = n1 Gc ∨ b = n2 Gc then L0 else b

theorem old_ne {b : Nat} (hb : b ∈ Gc.leaves) : b ≠ n1 Gc ∧ b ≠ n2 Gc := by
  have := lt_base_leaf (P := P0) hb
  unfold n1 n2; omega

theorem P0_holders_in_P1 : ∀ o ∈ P0.holders, P1.isHolder o = true ∧ P1.isPoint o = P0.isPoint o ∧
    ∀ x ∈ V0, (x ∈ P1.ups o ↔ x ∈ P0.ups o) := by decide

theorem ups41 : ∀ x ∈ V0, (x ∈ P1.ups 4 ↔ x ∈ P0.ups 3) := by decide
theorem ups51 : ∀ x ∈ V0, (x ∈ P1.ups 5 ↔ x ∈ P0.ups 3) := by decide

theorem split_den_old (hG : P0.Completes Gc) {x b : Nat} (hx : x ∈ V0) (hb : b ∈ Gc.leaves) :
    P1.den (splitC Gc) x b ↔ P0.den Gc x b := by
  obtain ⟨h1, h2⟩ := old_ne hb
  simp only [den, splitC, h1, h2, ite_false]
  constructor
  · rintro ⟨o, ho, hxo⟩
    have hh := (P0.mem_holders).2 (hG.own b hb o ho).1
    exact ⟨o, ho, ((P0_holders_in_P1 o hh).2.2 x hx).1 hxo⟩
  · rintro ⟨o, ho, hxo⟩
    have hh := (P0.mem_holders).2 (hG.own b hb o ho).1
    exact ⟨o, ho, ((P0_holders_in_P1 o hh).2.2 x hx).2 hxo⟩

theorem split_completes (hG : P0.Completes Gc) (_hL0 : L0 ∈ Gc.leaves) : P1.Completes (splitC Gc) where
  edges e he := by
    obtain ⟨h1, h2⟩ := hG.edges e he
    exact ⟨List.mem_append_left _ h1, List.mem_append_left _ h2⟩
  own a ha o ho := by
    simp only [splitC, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha ho
    rcases ha with ha | ha | ha
    · obtain ⟨h1, h2⟩ := old_ne ha
      simp only [h1, h2, ite_false] at ho
      have hh := (P0.mem_holders).2 (hG.own a ha o ho).1
      obtain ⟨hH, hP, -⟩ := P0_holders_in_P1 o hh
      exact ⟨hH, fun hp => (hG.own a ha o ho).2 (hP ▸ hp)⟩
    · subst ha; simp at ho; subst ho
      exact ⟨by decide, fun h => absurd h (by decide)⟩
    · subst ha
      have : n2 Gc ≠ n1 Gc := by unfold n1 n2; omega
      simp [this] at ho; subst ho
      exact ⟨by decide, fun h => absurd h (by decide)⟩
  pres x hx hm := by
    have hx' : x ∈ [1, 2, 3, 4, 5] := hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
    rcases hx' with rfl | rfl | rfl | rfl | rfl
    · obtain ⟨a, ha, hd⟩ := hG.pres 1 (by decide) (by decide)
      exact ⟨a, List.mem_append_left _ ha, (split_den_old hG (by decide) ha).2 hd⟩
    · obtain ⟨a, ha, hd⟩ := hG.pres 2 (by decide) (by decide)
      exact ⟨a, List.mem_append_left _ ha, (split_den_old hG (by decide) ha).2 hd⟩
    · obtain ⟨a, ha, hd⟩ := hG.pres 3 (by decide) (by decide)
      exact ⟨a, List.mem_append_left _ ha, (split_den_old hG (by decide) ha).2 hd⟩
    · exact ⟨n1 Gc, by simp [splitC], 4, by simp [splitC], by decide⟩
    · have : n2 Gc ≠ n1 Gc := by unfold n1 n2; omega
      exact ⟨n2 Gc, by simp [splitC], 5, by simp [splitC, this], by decide⟩
  lic e _ := lic_trivial rfl rfl _ _
  kn e he := by
    have he' : e = (1, 2) := by simpa [P1] using he
    subst he'
    obtain ⟨f, hf, d1, d2⟩ := hG.kn (1, 2) (by decide)
    obtain ⟨l1, l2⟩ := hG.edges f hf
    exact ⟨f, hf, (split_den_old hG (by decide) l1).2 d1, (split_den_old hG (by decide) l2).2 d2⟩

theorem old_projection {b : Nat} (hb : b ∈ Gc.leaves) : splitρ Gc L0 b = b := by
  obtain ⟨h1,h2⟩ := old_ne hb
  simp [splitρ,h1,h2]

theorem split_den_all (hG : P0.Completes Gc) (hown : Gc.owner L0 = some 3)
    {x ℓ : Nat} (hx : x ∈ V0) (hℓ : ℓ ∈ (splitC Gc).leaves) :
    P1.den (splitC Gc) x ℓ ↔ P0.den Gc x (splitρ Gc L0 ℓ) := by
    simp only [splitC, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hℓ
    rcases hℓ with hℓ | rfl | rfl
    · have := old_ne hℓ
      simp only [splitρ, this.1, this.2, or_self, ite_false]
      exact split_den_old hG hx hℓ
    · simp only [splitρ, true_or, ite_true, den, splitC, ite_true, Option.some.injEq,
        exists_eq_left', hown]
      exact ups41 x hx
    · have : n2 Gc ≠ n1 Gc := by unfold n1 n2; omega
      simp only [splitρ, or_true, ite_true, den, splitC, this, ite_false, ite_true,
        Option.some.injEq, exists_eq_left', hown]
      exact ups51 x hx
theorem exists_L0 (hG : P0.Completes Gc) : ∃ L0 ∈ Gc.leaves, Gc.owner L0 = some 3 := by
  obtain ⟨a, ha, o, ho, hu⟩ := hG.pres 3 (by decide) (by decide)
  have hh := P0.mem_holders.mpr (hG.own a ha o ho).1
  have hk : ∀ z ∈ P0.holders, 3 ∈ P0.ups z → z = 3 := by decide
  exact ⟨a, ha, (hk o hh hu) ▸ ho⟩

end SplitConstruction

/-! ## New construction. Every edge of the old graph is pulled back along the
surjective projection of actual leaves. Parallel list entries have no effect
on this predicate. This is family coverage, not a claim that every Refine has
this edge structure. -/

section Pullback
variable {G : Comp} {L : Nat}

/-- Keep the owners of the historical split, allow all edges whose projected endpoints
are joined by an old edge. The three copies of L consequently have equal input profiles. -/
def clone (G : Comp) (L : Nat) : Comp :=
  let H := splitC G
  let p := splitρ G L
  { H with E := (H.leaves.product H.leaves).filter fun e => decide ((p e.1, p e.2) ∈ G.E) }

theorem clone_edge {a b : Nat} :
    (a,b) ∈ (clone G L).E ↔ a ∈ (splitC G).leaves ∧ b ∈ (splitC G).leaves ∧
      (splitρ G L a, splitρ G L b) ∈ G.E := by
  simp [clone, and_assoc]

theorem old_leaf {a : Nat} (ha : a ∈ G.leaves) : a ∈ (splitC G).leaves :=
  List.mem_append_left _ ha

theorem clone_old_edge (hG : P0.Completes G) {a b : Nat} (he : (a,b) ∈ G.E) :
    (a,b) ∈ (clone G L).E := by
  obtain ⟨ha,hb⟩ := hG.edges _ he
  exact clone_edge.mpr ⟨old_leaf ha, old_leaf hb, by simpa [old_projection ha,old_projection hb] using he⟩

theorem clone_completes (hG : P0.Completes G) (hL : L ∈ G.leaves) :
    P1.Completes (clone G L) where
  edges e he := ⟨(clone_edge.mp he).1, (clone_edge.mp he).2.1⟩
  own := (split_completes hG hL).own
  pres := (split_completes hG hL).pres
  lic _ _ := lic_trivial rfl rfl _ _
  kn e he := by
    obtain ⟨f,hf,hd,hd'⟩ := (split_completes hG hL).kn e he
    exact ⟨f, clone_old_edge hG hf, hd,hd'⟩

theorem projects_leaf (hL : L ∈ G.leaves) {a : Nat} (ha : a ∈ (clone G L).leaves) :
    splitρ G L a ∈ G.leaves := by
  change a ∈ G.leaves ++ [n1 G,n2 G] at ha
  rcases List.mem_append.mp ha with hold | hnew
  · simpa [old_projection hold] using hold
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hnew
    rcases hnew with rfl | rfl <;> simpa [splitρ] using hL

theorem clone_den (hG : P0.Completes G) (ho : G.owner L = some 3)
    {x a : Nat} (hx : x ∈ V0) (ha : a ∈ (clone G L).leaves) :
    P1.den (clone G L) x a ↔ P0.den G x (splitρ G L a) :=
  split_den_all hG ho hx ha

def cloneVal (G : Comp) (L : Nat) (w : LVal) : LVal := fun a f => w a (splitρ G L f)

theorem clone_incoming (hG : P0.Completes G) (ho : G.owner L = some 3)
    {a s : Nat} (ha : a ∈ (clone G L).leaves) (hs : s ∈ V0) :
    (∃ e ∈ (clone G L).E, P1.den (clone G L) s e.1 ∧ e.2 = a) ↔
      ∃ e ∈ G.E, P0.den G s e.1 ∧ e.2 = splitρ G L a := by
  constructor
  · rintro ⟨⟨u,v⟩, he, hu, rfl⟩
    obtain ⟨hf, _, hc⟩ := clone_edge.mp he
    exact ⟨_, hc, (clone_den hG ho hs hf).mp hu, rfl⟩
  · rintro ⟨⟨u,v⟩, he, hu, hv⟩
    have hu' := (hG.edges _ he).1
    refine ⟨(u,a), clone_edge.mpr ⟨old_leaf hu', ha, ?_⟩, (clone_den hG ho hs (old_leaf hu')).mpr ?_, rfl⟩
    · simpa [old_projection hu', ←hv] using he
    · simpa [old_projection hu'] using hu

theorem clone_local (hG : P0.Completes G) (ho : G.owner L = some 3)
    {w : LVal} {a : Nat} (ha : a ∈ (clone G L).leaves) :
    ∀ t : LF, (∀ x ∈ t.names, x ∈ V0) →
      (t.holds P1 (clone G L) (cloneVal G L w) a ↔ t.holds P0 G w (splitρ G L a))
  | .tt, _ | .ff, _ | .feat _, _ => Iff.rfl
  | .under x, hx => clone_den hG ho (hx x (by simp [LF.names])) ha
  | .inFrom x, hx => clone_incoming hG ho ha (hx x (by simp [LF.names]))
  | .not p, hn => not_congr (clone_local hG ho ha p hn)
  | .and p q, hn => and_congr
      (clone_local hG ho ha p (fun x hx => hn x (by simp [LF.names,hx])))
      (clone_local hG ho ha q (fun x hx => hn x (by simp [LF.names,hx])))
  | .or p q, hn => or_congr
      (clone_local hG ho ha p (fun x hx => hn x (by simp [LF.names,hx])))
      (clone_local hG ho ha q (fun x hx => hn x (by simp [LF.names,hx])))

theorem route_map_on {P P' : Pres} {H H' : Comp} (hH : P.Completes H)
    (f : Nat → Nat) (he : ∀ e ∈ H.E, (f e.1, f e.2) ∈ H'.E)
    {S T : List Nat} {k : Nat}
    (hd : ∀ x ∈ S ++ T, ∀ a ∈ H.leaves, P.den H x a → P'.den H' x (f a)) :
    P.Ans H S T k → P'.Ans H' S T k := by
  intro h
  have h' := (RouteP.restrict hH.edges).mp h
  apply RouteP.map f he _ _ h'
  · rintro a ⟨⟨x,hx,hxa⟩,ha⟩
    exact ⟨x,hx,hd x (List.mem_append_left _ hx) a ha hxa⟩
  · rintro a ⟨⟨x,hx,hxa⟩,ha⟩
    exact ⟨x,hx,hd x (List.mem_append_right _ hx) a ha hxa⟩

theorem clone_route (hG : P0.Completes G) (hL : L ∈ G.leaves) (ho : G.owner L = some 3)
    {S T : List Nat} {k : Nat} (hn : ∀ x ∈ S ++ T, x ∈ V0) :
    P1.Ans (clone G L) S T k ↔ P0.Ans G S T k := by
  constructor
  · apply route_map_on (clone_completes hG hL) (splitρ G L)
    · exact fun _ he => (clone_edge.mp he).2.2
    · exact fun x hx _ ha => (clone_den hG ho (hn x hx) ha).mp
  · apply route_map_on hG id
    · exact fun _ he => clone_old_edge hG he
    · exact fun x hx _ ha => (split_den_old hG (hn x hx) ha).mpr

theorem clone_holds (hG : P0.Completes G) (hL : L ∈ G.leaves) (ho : G.owner L = some 3) (w : LVal) :
    ∀ t : QF, (∀ x ∈ t.names, x ∈ V0) →
      (t.holds P1 (clone G L) (cloneVal G L w) ↔ t.holds P0 G w)
  | .tt, _ | .ff, _ => Iff.rfl
  | .route _ _ _, hn => clone_route hG hL ho hn
  | .ex x, hn => by
    have hx := hn x (by simp [QF.names])
    constructor
    · rintro ⟨a,ha,hd⟩
      exact ⟨_, projects_leaf hL ha, (clone_den hG ho hx ha).mp hd⟩
    · rintro ⟨a,ha,hd⟩
      exact ⟨a,old_leaf ha,(split_den_old hG hx ha).mpr hd⟩
  | .exs x p, hn => by
    have hx := hn x (by simp [QF.names])
    have hp := fun y (hy : y ∈ p.names) => hn y (by simp [QF.names,hy])
    constructor
    · rintro ⟨a,ha,hd,ht⟩
      exact ⟨_,projects_leaf hL ha,(clone_den hG ho hx ha).mp hd,(clone_local hG ho ha p hp).mp ht⟩
    · rintro ⟨a,ha,hd,ht⟩
      refine ⟨a,old_leaf ha,(split_den_old hG hx ha).mpr hd,(clone_local hG ho (old_leaf ha) p hp).mpr ?_⟩
      simpa [old_projection ha] using ht
  | .alls x p, hn => by
    have hx := hn x (by simp [QF.names])
    have hp := fun y (hy : y ∈ p.names) => hn y (by simp [QF.names,hy])
    constructor
    · intro h a ha hd
      have := (clone_local hG ho (old_leaf ha) p hp).mp (h a (old_leaf ha) ((split_den_old hG hx ha).mpr hd))
      simpa [old_projection ha] using this
    · intro h a ha hd
      exact (clone_local hG ho ha p hp).mpr (h _ (projects_leaf hL ha) ((clone_den hG ho hx ha).mp hd))
  | .not p, hn => not_congr (clone_holds hG hL ho w p hn)
  | .and p q, hn => and_congr
      (clone_holds hG hL ho w p (fun x hx => hn x (by simp [QF.names,hx])))
      (clone_holds hG hL ho w q (fun x hx => hn x (by simp [QF.names,hx])))
  | .or p q, hn => or_congr
      (clone_holds hG hL ho w p (fun x hx => hn x (by simp [QF.names,hx])))
      (clone_holds hG hL ho w q (fun x hx => hn x (by simp [QF.names,hx])))

end Pullback

/-- Every old-vocabulary premise and question, including local incoming incidence and
bounded positive-length routes, has the same answer field on these two presentations. -/
theorem full_split_fields (p q : QF) (hp : ∀ x ∈ p.names, x ∈ V0) (hq : ∀ x ∈ q.names, x ∈ V0) :
    qField P1 p q = qField P0 p q := by
  ext b
  constructor
  · rintro ⟨G,w,hG,hp',hq'⟩
    have ok : RelabelOK P1 P0 k10 V0 := relabelOK_of (by decide)
    exact ⟨_,w,relabel_completes ok hG,(relabel_holds ok hG p hp).mpr hp',
      (relabel_holds ok hG q hq).trans hq'⟩
  · rintro ⟨G,w,hG,hp',hq'⟩
    obtain ⟨L,hL,ho⟩ := exists_L0 hG
    exact ⟨_,_,clone_completes hG hL,(clone_holds hG hL ho w p hp).mpr hp',
      (clone_holds hG hL ho w q hq).trans hq'⟩


/-! ## The same pair in the native bound-leaf language. Its equality atom can
distinguish two anonymous portions of 3 without naming either new child. -/

open Form.LeafClaim

def atLeastTwo : Claim := .ex 0 3 (.ex 1 3 (.not (.same 0 1)))

theorem atLeastTwo_iff (P : Pres) (G : Comp) :
    Claim.holds P G Env.empty atLeastTwo ↔
      ∃ a ∈ G.leaves, P.den G 3 a ∧ ∃ b ∈ G.leaves, P.den G 3 b ∧ a ≠ b := by
  simp [Claim.holds,atLeastTwo,PF.holds,leafOf,Function.update, and_assoc]
  grind

def oneConnector : Comp :=
  ⟨[1,100], fun a => if a = 1 then some 1 else if a = 100 then some 3 else none, [(1,100)]⟩

def twoConnectors : Comp :=
  ⟨[1,100,101], fun a => if a = 1 then some 1 else if a = 100 ∨ a = 101 then some 3 else none, [(1,100)]⟩

theorem coarse_both_counts :
    (∃ G, P0.Completes G ∧ Claim.holds P0 G Env.empty atLeastTwo) ∧
    (∃ G, P0.Completes G ∧ ¬ Claim.holds P0 G Env.empty atLeastTwo) := by
  constructor
  · refine ⟨twoConnectors, (P0.completesB_iff _).mp (by decide), (atLeastTwo_iff _ _).mpr ?_⟩
    exact ⟨100,by decide,(P0.denB_iff).mp (by decide),101,by decide,(P0.denB_iff).mp (by decide),by decide⟩
  · refine ⟨oneConnector, (P0.completesB_iff _).mp (by decide), ?_⟩
    rw [atLeastTwo_iff]
    rintro ⟨a,ha,hd,b,hb,he,hn⟩
    have unique : ∀ z ∈ oneConnector.leaves, P0.denB oneConnector 3 z = true → z = 100 := by decide
    exact hn ((unique a ha (P0.denB_iff.mpr hd)).trans (unique b hb (P0.denB_iff.mpr he)).symm)

theorem fine_needs_two {G : Comp} (hG : P1.Completes G) : Claim.holds P1 G Env.empty atLeastTwo := by
  obtain ⟨a,ha,oa,hoa,h4⟩ := hG.pres 4 (by decide) (by decide)
  obtain ⟨b,hb,ob,hob,h5⟩ := hG.pres 5 (by decide) (by decide)
  have own4 : ∀ z ∈ P1.holders, 4 ∈ P1.ups z → z = 4 := by decide
  have own5 : ∀ z ∈ P1.holders, 5 ∈ P1.ups z → z = 5 := by decide
  obtain rfl := own4 _ (P1.mem_holders.mpr (hG.own a ha oa hoa).1) h4
  obtain rfl := own5 _ (P1.mem_holders.mpr (hG.own b hb ob hob).1) h5
  refine (atLeastTwo_iff _ _).mpr ⟨a, ha, ⟨4,hoa,by decide⟩, b, hb, ⟨5,hob,by decide⟩, ?_⟩
  intro hab
  subst b
  simp_all

/-- The native old-name count is determined true on P1 and undetermined on P0,
although all old-name QF inquiry fields agree. -/
theorem native_separates_full_split :
    (∃ G, P1.Completes G) ∧ (∀ G, P1.Completes G → Claim.holds P1 G Env.empty atLeastTwo) ∧
    (∃ G, P0.Completes G ∧ Claim.holds P0 G Env.empty atLeastTwo) ∧
    (∃ G, P0.Completes G ∧ ¬ Claim.holds P0 G Env.empty atLeastTwo) := by
  obtain ⟨G,hG,_⟩ := coarse_both_counts.1
  obtain ⟨L,hL,_⟩ := exists_L0 hG
  exact ⟨⟨_,clone_completes hG hL⟩,fun _ h => fine_needs_two h, coarse_both_counts⟩

end OrgLawsRecovery
