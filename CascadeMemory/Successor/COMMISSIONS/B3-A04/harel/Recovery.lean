import COMMISSIONS.«B3-A04».harel.Config

/-!
# Observation under menus of guarded transitions

Retrospective research on B3-A04. The probes are separately selectable experiments
on the same initial configuration. Their availability is supplied. Only beta is
the particular guarded operation selected in the original investigation.
-/

namespace Cascade.B3A04.Recovery

open Cascade.B3A04 Cascade.Sufficiency

/-- Three realized answers to the joint question about present A and after-beta B. -/
def betaClass : Cfg → Fin 3
  | (.B, _) => 0
  | (.C, .G) => 2
  | (.C, _) => 1

theorem betaClass_surjective : Function.Surjective betaClass := by
  unfold Function.Surjective
  decide

theorem betaClass_kernel : ∀ c c' : Cfg, betaClass c = betaClass c' ↔
    viewA c = viewA c' ∧ afterB c = afterB c' := by decide

/-- The class records precisely the distinctions required by both decoders. -/
theorem betaClass_coarsest {V : Type} (v : Cfg → V) (now : V → AMode)
    (after : V → Bool) (hn : ∀ c, viewA c = now (v c))
    (ha : ∀ c, afterB c = after (v c)) {c c' : Cfg} (h : v c = v c') :
    betaClass c = betaClass c' :=
  (betaClass_kernel c c').2 ⟨(hn c).trans ((congrArg now h).trans (hn c').symm),
    (ha c).trans ((congrArg after h).trans (ha c').symm)⟩

theorem beta_step_idempotent : ∀ c : Cfg,
    (stepβ (stepβ c).1).1 = (stepβ c).1 := by decide

/-- Exactly which families permit a decoder from A alone? -/
theorem local_beta_suff_iff (Γ : Set Cfg) :
    (∃ f : AMode → Bool, SuffOn Γ afterB viewA f) ↔
      ¬ (((AMode.C, DMode.G) : Cfg) ∈ Γ ∧
         (((AMode.C, DMode.E) : Cfg) ∈ Γ ∨ ((AMode.C, DMode.F) : Cfg) ∈ Γ)) := by
  classical
  constructor
  · rintro ⟨f, hf⟩ ⟨hg, he | hF⟩
    · have hg' := hf (.C, .G) hg
      have he' := hf (.C, .E) he
      change true = f .C at hg'
      change false = f .C at he'
      exact Bool.noConfusion (hg'.trans he'.symm)
    · have hg' := hf (.C, .G) hg
      have hF' := hf (.C, .F) hF
      change true = f .C at hg'
      change false = f .C at hF'
      exact Bool.noConfusion (hg'.trans hF'.symm)
  · intro h
    by_cases hg : ((AMode.C, DMode.G) : Cfg) ∈ Γ
    · refine ⟨fun _ => true, ?_⟩
      rintro ⟨a, d⟩ hmem
      cases a <;> cases d <;> first | rfl | exact (h ⟨hg, Or.inl hmem⟩).elim | exact (h ⟨hg, Or.inr hmem⟩).elim
    · refine ⟨fun a => a == .B, ?_⟩
      rintro ⟨a, d⟩ hmem
      cases a <;> cases d <;> first | rfl | exact (hg hmem).elim

def flipA : AMode → AMode
  | .B => .C
  | .C => .B

/-- Observe membership in B after attempting a flip from s, guarded by in(g). -/
def probe (s : AMode) (g : DMode) (c : Cfg) : Bool :=
  cmem AMode.B.blob ((Trans.mk s.blob (flipA s).blob (some g.blob)).fire (ι c)).1

theorem probe_agree_iff : ∀ (s : AMode) (g : DMode) (c c' : Cfg),
    viewA c = viewA c' →
      (probe s g c = probe s g c' ↔ (s = viewA c → (c.2 = g ↔ c'.2 = g))) := by
  decide

/-- A menu specifies which elementary tests are available at each source A mode. -/
def menuEquiv (available : AMode → DMode → Prop) (c c' : Cfg) : Prop :=
  viewA c = viewA c' ∧ ∀ s g, available s g → probe s g c = probe s g c'

theorem menuEquiv_iff (available : AMode → DMode → Prop) (c c' : Cfg) :
    menuEquiv available c c' ↔ viewA c = viewA c' ∧
      ∀ g, available (viewA c) g → (c.2 = g ↔ c'.2 = g) := by
  constructor
  · rintro ⟨ha, htests⟩
    exact ⟨ha, fun g hg => ((probe_agree_iff _ _ _ _ ha).1 (htests _ _ hg)) rfl⟩
  · rintro ⟨ha, hguards⟩
    refine ⟨ha, fun s g hg => (probe_agree_iff s g c c' ha).2 ?_⟩
    rintro rfl
    exact hguards g hg

/-- Two of the three D guards at each source suffice, since all-negative identifies G. -/
theorem two_guards_separate : ∀ c c' : Cfg,
    (viewA c = viewA c' ∧ ∀ g : DMode, g ≠ .G → (c.2 = g ↔ c'.2 = g)) ↔ c = c' := by
  decide

theorem separating_menu (c c' : Cfg) :
    menuEquiv (fun _ g => g ≠ .G) c c' ↔ c = c' :=
  (menuEquiv_iff _ c c').trans (two_guards_separate c c')

/-- Once occurrence tokens are forgotten, a mixed pair can be realized on a third occasion. -/
theorem free_equals_joint_iff {I A D : Type} (a : I → A) (d : I → D) :
    Set.range (fun p : I × I => (a p.1, d p.2)) = Set.range (fun i => (a i, d i)) ↔
      ∀ i j, ∃ k, a k = a i ∧ d k = d j := by
  constructor
  · intro h i j
    have hm : (a i, d j) ∈ Set.range (fun p : I × I => (a p.1, d p.2)) :=
      ⟨(i, j), rfl⟩
    rw [h] at hm
    obtain ⟨k, hk⟩ := hm
    exact ⟨k, congrArg Prod.fst hk, congrArg Prod.snd hk⟩
  · intro h
    ext v
    constructor
    · rintro ⟨⟨i, j⟩, rfl⟩
      obtain ⟨k, hk, hk'⟩ := h i j
      exact ⟨k, Prod.ext hk hk'⟩
    · rintro ⟨k, rfl⟩
      exact ⟨(k, k), rfl⟩

end Cascade.B3A04.Recovery
