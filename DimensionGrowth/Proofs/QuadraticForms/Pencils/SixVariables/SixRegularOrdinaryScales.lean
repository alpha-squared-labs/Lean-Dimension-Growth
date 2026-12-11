/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularOrdinaryConicAverage
import DimensionGrowth.Proofs.Fourier.CubicRatio.Descent.RatioManuscriptDescent
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularCharacterRowAssembly
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularConicScaleBound

/-! The ordinary regular scalars in the original normalized transform,
and the resulting number-field regular-pencil estimate with its sevenfold base. -/
public noncomputable section
open Finset MvPolynomial
open scoped Classical
namespace DimensionGrowth.SixRegular
open SixRegularPencil
set_option autoImplicit false

theorem characterOrdinaryRegularBound_of_ratioDescent (descent : Claim.ratioDescent referenceEtale) :
    characterOrdinaryRegularBound := by
  obtain ⟨b,p,C,estimate⟩ := ordinaryConicAverage_bound_of_ratioDescent descent
  refine ⟨b,max p 3,(C:ℝ)+12,by positivity,?_⟩
  intro k _ _ F P large geo _ reg _ ranks model ψ nt
  have char : 3 < ringChar k := (le_max_right ..).trans_lt large
  have nonzero (n : ℕ) (pos : 0 < n) (small : n ≤ 3) : (n:k) ≠ 0 := fun h ↦
    (small.trans_lt char).not_ge (Nat.le_of_dvd pos ((ringChar.spec k n).mp h))
  let : NeZero (2:k) := ⟨nonzero 2 (by decide) (by decide)⟩
  let : NeZero (3:k) := ⟨nonzero 3 (by decide) (by decide)⟩
  have odd : ringChar k ≠ 2 := by omega
  obtain ⟨d,ns⟩ := FiniteField.exists_nonsquare (F:=k) odd
  have geometricMinimum : (geometricPencil P).minRank 3 := fun t nt ↦ (geometricPencil_matrix P t) ▸ ranks t nt
  obtain ⟨E,closed,proper,complex,bound⟩ := estimate k (by omega) P reg geometricMinimum ψ nt d (fun h ↦ ns (h ▸ IsSquare.zero))
  refine ⟨E,closed,proper,complex,?_⟩
  intro h w _
  apply regularScalesPiece_bound_of_conicAverage ψ nt odd geo.1 P reg model h w _ d ns C
  · intro U hu
    exact (mem_filter.mp (mem_sdiff.mp (mem_sdiff.mp hu).1).1).2
  · intro U hu
    obtain ⟨hx,out⟩ := mem_sdiff.mp hu
    obtain ⟨hz,nc⟩ := mem_sdiff.mp hx
    exact bound F h w U (mem_filter.mp hz).2 nc out
  · exact Nat.cast_nonneg _

theorem characterOrdinaryRegularBound_proved : characterOrdinaryRegularBound :=
  characterOrdinaryRegularBound_of_ratioDescent RatioLeray.manuscriptRatioDescent_reference

/-- The original number-field bounds with the given sevenfold estimate
and the determinant comparison on its regular six-variable residue pencil. -/
theorem regularPencils_of_sevenfolds_of_ratioDescent (seven : Claim.cubicSevenfolds)
    (descent : Claim.ratioDescent referenceEtale) :
    Claim.sixVariableRegularPencil ∧ Claim.eightVariableRegularQuotient :=
  regularPencils_of_characterOrdinaryBound seven (characterOrdinaryRegularBound_of_ratioDescent descent)

/-- The two complete number-field claims, for every fixed number field
and all heights, given the sevenfold input used by the projective reduction. -/
theorem regularPencils_of_sevenfolds (seven : Claim.cubicSevenfolds) :
    Claim.sixVariableRegularPencil ∧ Claim.eightVariableRegularQuotient :=
  regularPencils_of_characterOrdinaryBound seven characterOrdinaryRegularBound_proved

end DimensionGrowth.SixRegular
