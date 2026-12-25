import Cascade.Standin

/-!
# Gluing stand-ins

`glue p q` declares everything that `p` and `q` declare.  When both are consistent and neither excludes an edge that the
other allows (`Glues`, a decidable check), its completions are, up to the order and repetition of slots and edges, the
unions of a completion of `p` with one of `q` (`glue_family`).
-/

set_option autoImplicit false

namespace Cascade.Standin

open Prep

variable {n : ℕ}

/-- The stand-in that declares what `p` and `q` declare over the same slots.  Its possible edges are those that each
side allows once its own exclusions and slots are applied. -/
def glue (p q : Standin n) : Standin n where
  ports := p.ports ++ q.ports
  named := p.named ++ q.named
  presentLo := p.presentLo ++ q.presentLo
  maybe := p.maybe ++ q.maybe
  known := p.known ++ q.known
  possible := p.hiN ++ q.hiN
  excluded := p.excluded ++ q.excluded

/-- Each side is consistent, and no edge that one side allows is excluded by the other. -/
def Glues (p q : Standin n) : Prop :=
  p.loOK = true ∧ q.loOK = true ∧ p.hiN.Disjoint q.excluded ∧ q.hiN.Disjoint p.excluded

instance (p q : Standin n) : Decidable (Glues p q) := by unfold Glues List.Disjoint; infer_instance

theorem glue_family {p q : Standin n} (h : Glues p q) (c : List (Fin n) × List GEdge) :
    c ∈ (glue p q).Γ ↔ ∃ c₁ ∈ p.Γ, ∃ c₂ ∈ q.Γ,
      (∀ u, u ∈ c.1 ↔ u ∈ c₁.1 ∨ u ∈ c₂.1) ∧ ∀ e, e ∈ c.2 ↔ e ∈ c₁.2 ∨ e ∈ c₂.2 := by
  obtain ⟨hp, hq, hpq, hqp⟩ := h
  have hon {r : Standin n} {P : List (Fin n)} {e : GEdge} (hr : e ∈ r.hiN) (hP : onSlots P e = true) :
      onSlots (P.filter (· ∈ r.upSlots)) e = true := by
    have hr := ((edgeOK_iff r e).1 (List.mem_filter.1 hr).2).1
    simp only [onSlots, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hr hP ⊢
    obtain ⟨⟨u, hu, hu'⟩, v, hv, hv'⟩ := hr
    obtain ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ := hP
    obtain rfl : a = u := Fin.ext (ha'.trans hu'.symm)
    obtain rfl : b = v := Fin.ext (hb'.trans hv'.symm)
    exact ⟨⟨a, by simp [ha, hu], ha'⟩, b, by simp [hb, hv], hb'⟩
  have part {r : Standin n} (hr : r.loOK = true) (h₁ : ∀ u ∈ r.presentLo, u ∈ c.1) (h₂ : ∀ e ∈ r.known, e ∈ c.2)
      (h₃ : ∀ e ∈ c.2, onSlots c.1 e = true) :
      (c.1.filter (· ∈ r.upSlots), c.2.filter (· ∈ r.hiN)) ∈ r.Γ := by
    refine ⟨fun u hu => ?_, fun u hu => ?_, fun e he => ?_, fun e he => ?_, fun e he => ?_, fun e he => ?_⟩
    · simpa [upSlots, hu] using h₁ u hu
    · simpa using (List.mem_filter.1 hu).2
    · simpa using ⟨h₂ e he, known_sub_hiN r hr e he⟩
    · have : e ∈ r.hiN := by simpa using (List.mem_filter.1 he).2
      exact List.mem_append.1 (List.mem_filter.1 this).1
    · have : e ∈ r.hiN := by simpa using (List.mem_filter.1 he).2
      exact ((edgeOK_iff r e).1 (List.mem_filter.1 this).2).2
    · exact hon (by simpa using (List.mem_filter.1 he).2) (h₃ e (List.mem_filter.1 he).1)
  constructor
  · rintro ⟨h1, h2, h3, h4, -, h6⟩
    simp only [glue, upSlots, List.mem_append] at h1 h2 h3 h4
    refine ⟨_, part hp (fun u hu => h1 u (.inl hu)) (fun e he => h3 e (.inl he)) h6,
      _, part hq (fun u hu => h1 u (.inr hu)) (fun e he => h3 e (.inr he)) h6, fun u => ?_, fun e => ?_⟩
    · have := h2 u
      simp only [List.mem_filter, upSlots, List.mem_append, decide_eq_true_eq]
      tauto
    · have := h4 e
      have := known_sub_hiN p hp e
      have := known_sub_hiN q hq e
      simp only [List.mem_filter, decide_eq_true_eq]
      tauto
  · rintro ⟨c₁, h₁, c₂, h₂, hs, he⟩
    have hh₁ := ((edges_family p c₁.2).1 ⟨_, h₁⟩).2.2
    have hh₂ := ((edges_family q c₂.2).1 ⟨_, h₂⟩).2.2
    obtain ⟨a1, a2, a3, -, a5, a6⟩ := h₁
    obtain ⟨b1, b2, b3, -, b5, b6⟩ := h₂
    simp only [upSlots, List.mem_append] at a2 b2
    refine ⟨fun u hu => (hs u).2 ?_, fun u hu => ?_, fun e hk => (he e).2 ?_, fun e hk => .inr ?_, fun e hk hx => ?_,
      fun e hk => ?_⟩
    · exact (List.mem_append.1 hu).imp (a1 u) (b1 u)
    · have := a2 u
      have := b2 u
      have := (hs u).1 hu
      simp only [glue, upSlots, List.mem_append]
      tauto
    · exact (List.mem_append.1 hk).imp (a3 e) (b3 e)
    · exact List.mem_append.2 (((he e).1 hk).imp (hh₁ e) (hh₂ e))
    · obtain hk | hk := (he e).1 hk <;> obtain hx | hx := List.mem_append.1 hx
      · exact a5 e hk hx
      · exact hpq (hh₁ e hk) hx
      · exact hqp (hh₂ e hk) hx
      · exact b5 e hk hx
    · obtain hk | hk := (he e).1 hk
      · exact onSlots_mono (fun u hu => (hs u).2 (.inl hu)) (a6 e hk)
      · exact onSlots_mono (fun u hu => (hs u).2 (.inr hu)) (b6 e hk)

end Cascade.Standin
