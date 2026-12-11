/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Statements.Cubics
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates

/-! The count required by the count for pencils with moving radicals after removing every pencil covered
by the regular-modulo-radical input of the count for pencils regular modulo the common radical. -/
public noncomputable section
namespace DimensionGrowth

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

/-- An effective pencil at the required width, for a cubic having no
geometric presentation that is regular modulo its common radical. -/
@[expose] def movingOnlyPencilFamily (K : Type) [Field K] (n s : ℕ) : Family K n :=
  fun F _ ↦ (∃ m ≥ s, pencilCase F m fun _ ↦ True) ∧
    ¬∃ m, pencilCase F m Pencil.regularModRadical

private theorem estimates_iff_movingOnly (s : ℕ) (ε : ℝ)
    (regular : cubicEstimate K n
      (fun F _ ↦ s+2≤effective F ∧ ∃ m, pencilCase F m Pencil.regularModRadical) ε) :
    cubicEstimate K n (fun F _ ↦ ∃ m ≥ s, pencilCase F m fun _ ↦ True) ε ↔
    cubicEstimate K n (movingOnlyPencilFamily K n s) ε := by
  constructor
  · rintro ⟨C,pos,all⟩
    exact ⟨C,pos,fun F geo B large h ↦ all F geo B large h.1⟩
  · rintro ⟨C,pc,moving⟩
    obtain ⟨A,pa,reg⟩ := regular
    refine ⟨max A C,lt_max_of_lt_left pa,?_⟩
    intro F geo B large all
    by_cases has : ∃ m, pencilCase F m Pencil.regularModRadical
    · obtain ⟨m,width,P,size,_⟩ := all
      exact (reg F geo B large ⟨by omega,has⟩).weaken
        (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
    · exact (moving F geo B large ⟨all,has⟩).weaken
        (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))

/-- Assuming `Claim.largeRegularModuloRadical`, the exact remaining `Claim.movingRadicals` estimates are the
positive-epsilon estimate at seven and the sharp estimate at eight
tangential coordinates, each restricted to the disjoint moving family. -/
theorem movingRadicals_iff_movingOnly (regular : Claim.largeRegularModuloRadical) :
    Claim.movingRadicals ↔ ∀ (K : Type) [Field K] [NumberField K] (n : ℕ),
      withEpsilon K n (movingOnlyPencilFamily K n 7) ∧ sharp K n (movingOnlyPencilFamily K n 8) := by
  constructor
  · intro all K _ _ n
    obtain ⟨eps,sharp⟩ := all K n
    exact ⟨fun ε pos ↦ (estimates_iff_movingOnly 7 ε ((regular K n).1 ε pos)).mp (eps ε pos),
      (estimates_iff_movingOnly 8 0 (regular K n).2).mp sharp⟩
  · intro remaining K _ _ n
    obtain ⟨eps,sharp⟩ := remaining K n
    exact ⟨fun ε pos ↦ (estimates_iff_movingOnly 7 ε ((regular K n).1 ε pos)).mpr (eps ε pos),
      (estimates_iff_movingOnly 8 0 (regular K n).2).mpr sharp⟩

end DimensionGrowth
