import Organization.Language.RivalTranslation
import Cascade.Language.Table

/-! RR-09. Possible shared positive-existential answers for the actual landing rival. -/
namespace ThirdAssemblyRecovery
open Cascade.Language Cascade.Language.Completions Form
open Organization.Rival Organization.Integrated Organization.Language.RivalTranslation
open Organization.Indispensable (sOf)

def shape (n : Nat) : Comp := Gl (leafOf n) (refOf n)

def representative (n : Nat) : Nat := if n = 0 then 0 else if n = 1 then 1 else 2

theorem representative_spec (n : Nat) :
    representative n < 3 ∧ refOf (representative n) = refOf n := by
  by_cases h0 : n = 0 <;> by_cases h1 : n = 1 <;> simp [representative,refOf,h0,h1]

def shapeHom (P : Pres) (n m : Nat) (h : refOf m = refOf n) :
    Hom (compInterp P (shape n)) (compInterp P (shape m)) := by
  apply homInto P (shape m) n (fq := 1) (f3 := 10) (f4 := 11) (ft := leafOf m)
  · simp [shape,Gl]
  · simp [shape,Gl]
  · simp [shape,Gl]
  · simp [shape,Gl]
  · rfl
  · rfl
  · rfl
  · exact (Gl_owner_leaf m).trans (congrArg some h)
  · exact List.mem_singleton_self _

theorem licensed_rep (T : Prem) (n : Nat) (hn : n < 3)
    (hl : (τ T).lic (some 1) (some (refOf n)) = true) : ∃ s ∈ ΓT T, s.land = n := by
  have facts := PBv_facts (T.outEv && T.persp) (T.outEv && T.interior && T.cross)
  have e : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases e with rfl | rfl | rfl
  · have h0 : (τ T).lic (some 1) (some (refOf 0)) = !(T.outEv && T.persp) :=
      facts.2.2.2.2.2.2.2.2.2.1
    rw [h0] at hl
    cases hoe : T.outEv
    · exact ⟨mk 0 0 false (sOf [1,3]) stdCls, ⟨by decide, rfl, fun h => absurd h (by simp [hoe]),
          fun _ => rfl, fun _ => interior_std, fun _ => cross_std _ (by decide) (by decide)⟩, rfl⟩
    · have hpe : T.persp = false := by simpa [hoe] using hl
      exact ⟨mk 0 0 true (sOf [0,1,3]) stdCls, ⟨by decide,rfl,fun _ => rfl,
          fun h => absurd h (by simp [hpe]), fun _ => interior_std,
          fun _ => cross_std _ (by decide) (by decide)⟩, rfl⟩
  · exact ⟨base,base_mem_ΓT T,rfl⟩
  · have h2 : (τ T).lic (some 1) (some (refOf 2)) = !(T.outEv && T.interior && T.cross) :=
      facts.2.2.2.2.2.2.2.2.2.2
    rw [h2] at hl
    cases hoe : T.outEv
    · exact ⟨mk 2 2 false (sOf [1,3]) stdCls, ⟨by decide,rfl,fun h => absurd h (by simp [hoe]),
          fun _ => rfl, fun _ => interior_std, fun _ => cross_std _ (by decide) (by decide)⟩,rfl⟩
    · cases hie : T.interior
      · exact ⟨mk 2 2 true (sOf [1,2,3]) (bodyAt 2), ⟨by decide,rfl,fun _ => rfl,fun _ => rfl,
            fun h => absurd h (by simp [hie]),fun _ => cross_bodyAt 2 (by decide) _ (by decide) (by decide)⟩,rfl⟩
      · have hce : T.cross = false := by simpa [hoe,hie] using hl
        exact ⟨mk 2 2 true (sOf [1,2,3]) stdCls, ⟨by decide,rfl,fun _ => rfl,fun _ => rfl,
            fun _ => interior_std,fun h => absurd h (by simp [hce])⟩,rfl⟩

theorem possible_iff_shapes (T : Prem) {φ : Formula compSig} (hφ : φ.PosEx) :
    (∃ s ∈ ΓT T, sat (compInterp (τ T) (J s)) Assign.empty φ) ↔
    ∃ n < 3, (τ T).lic (some 1) (some (refOf n)) = true ∧ sat (compInterp (τ T) (shape n)) Assign.empty φ := by
  constructor
  · rintro ⟨s,hs,h⟩
    have ⟨hn,ho⟩ := representative_spec s.land
    exact ⟨_,hn,by rw [ho]; exact J_lic T hs,(shapeHom (τ T) _ _ ho).sentence_of_posEx hφ h⟩
  · rintro ⟨n,hn,hl,h⟩
    obtain ⟨s,hs,e⟩ := licensed_rep T n hn hl
    exact ⟨s,hs,by simpa only [J,shape,e] using h⟩

theorem possible_iff_top (T : Prem) {φ : Formula compSig} (hφ : φ.PosEx) :
    (∃ G, (τ T).Completes G ∧ sat (compInterp (τ T) G) Assign.empty φ) ↔
    sat (compInterp (τ T) (τ T).top) Assign.empty φ := by
  constructor
  · rintro ⟨G,hG,h⟩; exact (toTopHom hG).sentence_of_posEx hφ h
  · intro h
    have hc := (τ T).nonempty_iff.mp (show ∃ G, (τ T).Completes G from ⟨_,J_completes T (base_mem_ΓT T)⟩)
    exact ⟨_,(τ T).top_completes hc.1 hc.2,h⟩

def compTable (P : Pres) (G : Comp) : Table compSig where
  dom _ := G.leaves
  const _ := none
  holds
    | .edge => G.E.map (fun e => [e.1,e.2])
    | .den x => (G.leaves.filter (P.denB G x)).map (fun a => [a])

theorem table_exact (P : Pres) (G : Comp) : (compTable P G).toInterp = compInterp P G := by
  unfold Table.toInterp compInterp
  congr 1
  funext r es
  apply propext
  cases r with
  | edge =>
    cases es with
    | nil => simp [compTable,compHolds]
    | cons a rest =>
      cases rest with
      | nil => simp [compTable,compHolds]
      | cons b tail =>
        cases tail with
        | nil => simp [compTable,compHolds]
        | cons c tail => simp [compTable,compHolds]
  | den x =>
    cases es with
    | nil => simp [compTable,compHolds]
    | cons a rest =>
      cases rest with
      | nil => simp [compTable,compHolds,Pres.denB_iff]
      | cons b tail => simp [compTable,compHolds]

/-- Compare the rival's greatest model with the at most three admitted one-edge representatives. -/
def agree? (T : Prem) (φ : Formula compSig) : Bool :=
  let P := τ T
  φ.eval (compTable P P.top) Assign.empty ==
    (List.range 3).any (fun n => P.lic (some 1) (some (refOf n)) &&
      φ.eval (compTable P (shape n)) Assign.empty)

theorem agree_correct (T : Prem) {φ : Formula compSig} (hφ : φ.PosEx) :
    agree? T φ = true ↔
    ((∃ G, (τ T).Completes G ∧ sat (compInterp (τ T) G) Assign.empty φ) ↔
      ∃ s ∈ ΓT T, sat (compInterp (τ T) (J s)) Assign.empty φ) := by
  rw [possible_iff_top T hφ, possible_iff_shapes T hφ]
  unfold agree?
  rw [beq_iff_eq, Bool.eq_iff_iff]
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, Formula.eval_iff,table_exact]


/-- Existence of a false answer agrees by the historical certain-answer bridge. -/
theorem possible_false_iff (T : Prem) {φ : Formula compSig} (hφ : φ.PosEx) :
    (∃ G, (τ T).Completes G ∧ ¬sat (compInterp (τ T) G) Assign.empty φ) ↔
    ∃ s ∈ ΓT T, ¬sat (compInterp (τ T) (J s)) Assign.empty φ := by
  classical
  have h := not_congr (certain_posEx_iff T hφ)
  push Not at h
  exact h.symm

/-- The Boolean test also compares possible truth in the lifted shared vocabulary
of the two attributed families. -/
theorem lifted_agree_correct (T : Prem) {φ : Formula compSig} (hφ : φ.PosEx) :
    agree? T φ = true ↔
    ((∃ I ∈ rivalFam T, sat I Assign.empty (lift φ)) ↔
      ∃ I ∈ integratedFam T, sat I Assign.empty (lift φ)) := by
  rw [agree_correct T hφ]
  have hr : (∃ I ∈ rivalFam T, sat I Assign.empty (lift φ)) ↔
      ∃ G, (τ T).Completes G ∧ sat (compInterp (τ T) G) Assign.empty φ := by
    constructor
    · rintro ⟨_,⟨G,α,hG,rfl⟩,h⟩
      exact ⟨G,hG,(sat_lift _ _ _ _ _).mp h⟩
    · rintro ⟨G,hG,h⟩
      exact ⟨_,⟨G,fun _ _ => False,hG,rfl⟩,(sat_lift _ _ _ _ _).mpr h⟩
  have hs : (∃ I ∈ integratedFam T, sat I Assign.empty (lift φ)) ↔
      ∃ s ∈ ΓT T, sat (compInterp (τ T) (J s)) Assign.empty φ := by
    constructor
    · rintro ⟨_,⟨s,hs,rfl⟩,h⟩
      exact ⟨s,hs,(sat_lift _ _ _ _ _).mp h⟩
    · rintro ⟨s,hs,h⟩
      exact ⟨_,⟨s,hs,rfl⟩,(sat_lift _ _ _ _ _).mpr h⟩
  rw [hr,hs]

example : agree? ⟨true,true,true,false⟩ twoLandings = false := by decide

example : agree? full (routeFml [1] [4] 1) = true := by decide

end ThirdAssemblyRecovery
