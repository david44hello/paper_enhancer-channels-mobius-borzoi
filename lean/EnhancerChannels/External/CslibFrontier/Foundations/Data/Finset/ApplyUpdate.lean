/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
-- Taken from https://github.com/cslib-community/cslib-frontier, commit f0eaf35eb76b91b54f5f62da8358e3f423a724d5,
-- file CslibFrontier/Foundations/Data/Finset/ApplyUpdate.lean. Shortened to the declarations needed here, and adapted to Lean 4.35.0.

module

public import Mathlib

/-! # Products and sums over an updated function -/

public section

namespace Finset

/-! ### Updating one coordinate in a product or sum -/

/-- Changing the argument at `i ∈ s` changes only the `i`-th factor of a product whose `j`-th
factor depends only on the `j`-th argument. -/
@[to_additive /-- Changing the argument at `i ∈ s` changes only the `i`-th summand of a sum whose
`j`-th summand depends only on the `j`-th argument. -/]
theorem prod_apply_update_of_mem {ι M : Type*} {α : ι → Type*} [CommMonoid M] [DecidableEq ι]
    {s : Finset ι} {i : ι} (hi : i ∈ s) (g : ∀ j, α j → M) (f : ∀ j, α j) (b : α i) :
    ∏ j ∈ s, g j (Function.update f i b j) = g i b * ∏ j ∈ s.erase i, g j (f j) := by
  rw [← mul_prod_erase s _ hi, Function.update_self]
  congr 1
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]

end Finset

