/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricPhysicalMask
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilScalarFibres
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilScalarFibres

/-! The degree-ten ordinary Fourier support gives the fifth-scale rows
for any selection of nine-variable regular scalar pairs bounded by q^5. -/

public noncomputable section
open MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth
open Pencil

theorem nineRegular_selectedPhysicalRows (projection : Claim.projectScalarStrata) (K : ℝ) (nonneg : 0≤K) :
    ∃ (A : ℝ) (b p₀ : ℕ),0≤A ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ (F : Poly k 9), F.IsHomogeneous 3 → ∀ (ψ : AddChar k ℂ), ψ≠1 →
      ∀ (T : Vec k (9+9) → Vec k 2 → ℂ),
      (∀ z a, T z a=0 ∨ T z a=quadricPhysicalPair F ψ (front z) (back z) a) →
      (∀ z a, ‖T z a‖≤K*residueSize k^(5:ℝ)) →
      fitsFifth (fun z ↦ scalarPlaneAverage (T z)) A b := by
  obtain ⟨b,p,W,fourier⟩ := quadricPhysicalPair_highSupport 6 10 (by decide) (by decide)
  let C := max K (W:ℝ)
  have nc : 0≤C := nonneg.trans (le_max_left ..)
  obtain ⟨A,d,ap,project⟩ := scalarPlaneAverage_fitsFifth projection 9 b 1 (by decide) (9/2) 5 C nc
    (by norm_num) (by norm_num)
  refine ⟨A,d,p,ap,?_⟩
  intro k _ _ char F hom ψ nt T select bound
  obtain ⟨S,cx,cod,off⟩ := fourier k char F hom ψ nt
  have qp : 0≤residueSize k := Nat.cast_nonneg _
  have one : 1≤residueSize k := by
    change (1:ℝ)≤(Fintype.card k:ℝ)
    exact_mod_cast Fintype.card_pos (α:=k)
  have each (z a) : ‖T z a‖≤C*residueSize k^(5:ℝ) :=
    (bound z a).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg qp _))
  apply project k S T cx cod
  · intro z
    exact average_norm_le _ _ ((sum_le_sum (fun a _ ↦ each z a)).trans_eq (by simp [Vec,residueSize]))
  · intro z a
    exact (each z a).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le one (by norm_num : (5:ℝ)≤9/2+1)) nc)
  · intro z a absent
    rcases select z a with zero | original
    · rw [zero,norm_zero]
      exact mul_nonneg nc (Real.rpow_nonneg qp _)
    · rw [original]
      exact (off z a absent).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg qp _))

end DimensionGrowth
