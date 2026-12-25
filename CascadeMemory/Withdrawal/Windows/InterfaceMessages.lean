import CascadeMemory.Withdrawal.Records.ExactRecords
import CascadeMemory.Withdrawal.Windows.JointField

/-!
# Messages across a cut

Let `T` be the interface values, `U` the left readings, both finite, and let the right sides be all sets of pairs of an
interface value and a right reading, with at least one right reading.  A message from the left side is sufficient if
equal messages give equal joint fields with every right side.  The bits it needs are counted by the interface relations
that can arise (`exists_message_iff`).  If every relation between `T` and `U` arises, `|T| * |U|` bits are needed and
enough (`exists_message_iff_of_full`).

If there are at least two values, each coordinate of the separator and of the reading is needed: without it two left
sides that some right side tells apart send the same message (`coordinate_needed`).

With a right side that carries every interface value
and reads a constant, the field depends only on the left readings (`field_of_const`).
-/

set_option autoImplicit false

namespace Cascade.Withdrawal.Windows

section Bits

variable {S L T U V : Type} [Finite T] [Finite U] [Nonempty V] (σ : L → T) (q : L → U) (A : S → Set L) {b : ℕ}

theorem exists_message_iff :
    (∃ m : S → Fin b → Bool, ∀ s s', m s = m s' →
      ∀ AR : Set (T × V), field σ Prod.fst q Prod.snd (A s) AR = field σ Prod.fst q Prod.snd (A s') AR) ↔
        Nat.clog 2 (Nat.card (Set.range fun s => rel σ q (A s))) ≤ b := by
  simp_rw [fields_eq_iff_rel_eq_canonical]
  exact Grounds.exists_bits_iff fun s => rel σ q (A s)

theorem exists_message_iff_of_full (h : Function.Surjective fun s => rel σ q (A s)) :
    (∃ m : S → Fin b → Bool, ∀ s s', m s = m s' →
      ∀ AR : Set (T × V), field σ Prod.fst q Prod.snd (A s) AR = field σ Prod.fst q Prod.snd (A s') AR) ↔
        Nat.card T * Nat.card U ≤ b := by
  have := Fintype.ofFinite T
  have := Fintype.ofFinite U
  rw [exists_message_iff, h.range_eq, Nat.card_congr (Equiv.Set.univ _)]
  simp [Nat.clog_pow]

end Bits

theorem coordinate_needed {K V W : Type} {sep reading : Set K} {c : K} (hc : c ∈ sep ∪ reading) {a b : V} (hab : a ≠ b)
    (qR : (K → V) → W) :
    let send (v : V) := {x : K → V | x c = v}
    let right := {y : K → V | c ∈ sep → y c = a}
    ({c}ᶜ : Set K).domRestrict '' send a = ({c}ᶜ : Set K).domRestrict '' send b ∧
      field sep.domRestrict sep.domRestrict reading.domRestrict qR (send a) right ≠
        field sep.domRestrict sep.domRestrict reading.domRestrict qR (send b) right := by
  classical
  have key (v w : V) : ({c}ᶜ : Set K).domRestrict '' {x : K → V | x c = v} ⊆
      ({c}ᶜ : Set K).domRestrict '' {x : K → V | x c = w} := by
    rintro _ ⟨x, -, rfl⟩
    exact ⟨Function.update x c w, by simp, funext fun k => Function.update_of_ne k.2 _ _⟩
  refine ⟨(key a b).antisymm (key b a), fun h => ?_⟩
  obtain ⟨⟨x, y⟩, ⟨hx, hy, hxy⟩, e⟩ := h.subset ⟨(fun _ => a, fun _ => a), ⟨rfl, fun _ => rfl, rfl⟩, rfl⟩
  rcases hc with hc | hc
  · exact hab ((hy hc).symm.trans ((congrFun hxy ⟨c, hc⟩).symm.trans hx))
  · exact hab ((congrFun (Prod.ext_iff.1 e).1 ⟨c, hc⟩).symm.trans hx)

section RightSides

variable {L R T U V : Type} {σL : L → T} {σR : R → T} {qL : L → U} {qR : R → V} {AL : Set L}

theorem field_of_const {AR : Set R} {c : V} (hσ : σR '' AR = Set.univ) (hq : ∀ r ∈ AR, qR r = c) :
    field σL σR qL qR AL AR = (qL '' AL) ×ˢ {c} := by
  ext ⟨u, v⟩
  constructor
  · rintro ⟨⟨l, r⟩, ⟨hl, hr, -⟩, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
    exact ⟨⟨l, hl, rfl⟩, hq r hr⟩
  · rintro ⟨⟨l, hl, rfl⟩, rfl⟩
    obtain ⟨r, hr, e⟩ := hσ.ge (Set.mem_univ (σL l))
    exact ⟨(l, r), ⟨hl, hr, e.symm⟩, Prod.ext rfl (hq r hr)⟩

end RightSides

end Cascade.Withdrawal.Windows
