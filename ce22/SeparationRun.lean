import ce22.Separation

/-! # CE-22 — operational separation: `runT` answers where `runC` refuses (kernel `decide`) -/

namespace CE22.Sep
open Cascade Prep Reduce Ops Combined Combined.Public

theorem runT_yes : isYes (runT Sw Iw rw (2 ^ 61)).val.1 = true := by decide +kernel
theorem runC_out : isOutC (runC Sw Iw rw (2 ^ 61)).val.1 = true := by decide

end CE22.Sep
