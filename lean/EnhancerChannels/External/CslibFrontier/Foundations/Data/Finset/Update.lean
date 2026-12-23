/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
-- Taken from https://github.com/cslib-community/cslib-frontier, commit f0eaf35eb76b91b54f5f62da8358e3f423a724d5,
-- file CslibFrontier/Foundations/Data/Finset/Update.lean. Shortened to the declarations needed here, and adapted to Lean 4.35.0.

module

public import Mathlib
import EnhancerChannels.External.CslibFrontier.Foundations.Data.Finset.ApplyUpdate

/-! # Sums, filters, and cardinalities over a single-coordinate update -/

public section

namespace Finset

variable {ι : Type*} {α : ι → Type*} [DecidableEq ι]

/-! ### Total sums over a single-coordinate update -/

/-- Updating one coordinate `i ∈ s` shifts a sum in an additive group by `g i b - g i (f i)`. -/
theorem sum_apply_update_eq_add_sub_of_mem {M : Type*} [AddCommGroup M] {s : Finset ι} {i : ι}
    (hi : i ∈ s) (g : ∀ j, α j → M) (f : ∀ j, α j) (b : α i) :
    ∑ j ∈ s, g j (Function.update f i b j) = (∑ j ∈ s, g j (f j)) + (g i b - g i (f i)) := by
  rw [sum_apply_update_of_mem hi g, sum_erase_eq_sub hi, add_comm, sub_add_eq_add_sub,
    add_sub_assoc]

end Finset
