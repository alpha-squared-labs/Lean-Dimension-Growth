/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularConstantPhase
import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularPencilMaximalSpace
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricShiftCriticalFibre
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import Mathlib.Algebra.MvPolynomial.Funext

/-! The isotropic tangential frequencies perpendicular to every binary
output have dimension at most three in the six-dimensional tangent space. -/
public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth.NineRegular
variable {K : Type} [Field K]

/-- Orthogonality to all coefficient vectors of the binary outputs, with
the pairing pulled back by the inverse of the original quadratic form. -/
def orthogonalFrequencySpace (A : Mat K 6) (B : Fin 6 → Poly K 2) : Submodule K (Vec K 6) :=
  ((Fintype.linearCombination K B).comp A.mulVecLin).ker

theorem mem_orthogonalFrequencySpace [Infinite K] (A : Mat K 6) (B : Fin 6 → Poly K 2) (v : Vec K 6) :
    v∈orthogonalFrequencySpace A B ↔ ∀ z : Vec K 2,dot (fun i ↦ eval z (B i)) (A *ᵥ v)=0 := by
  change Fintype.linearCombination K B (A *ᵥ v)=0 ↔ _
  have val (z : Vec K 2) : eval z (Fintype.linearCombination K B (A *ᵥ v)) =
      dot (fun i ↦ eval z (B i)) (A *ᵥ v) := by
    simp [Fintype.linearCombination_apply,smul_eq_C_mul,dot,mul_comm]
  exact ⟨fun eq z ↦ (val z).symm.trans (by rw [eq,map_zero]),
    fun eq ↦ MvPolynomial.funext fun z ↦ (val z).trans ((eq z).trans (map_zero _).symm)⟩

theorem orthogonalFrequencySpace_finrank (A : Mat K 6) (invertible : IsUnit A) (B : Fin 6 → Poly K 2)
    (rank : 2 ≤ finrank K (Submodule.span K (Set.range B))) : finrank K (orthogonalFrequencySpace A B)≤4 := by
  let D := (Fintype.linearCombination K B).comp A.mulVecLin
  have ran : D.range=Submodule.span K (Set.range B) :=
    (LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr (Matrix.mulVec_surjective_iff_isUnit.mpr invertible))).trans
      (Fintype.range_linearCombination K B)
  have dims := D.finrank_range_add_finrank_ker
  rw [ran,finrank_fin_fun] at dims
  change finrank K D.ker≤4
  omega

/-- A nondegenerate six-variable form cannot vanish on a four-space.
This is the additional frequency equation when the binary output has rank two. -/
theorem isotropicFrequency_dimension [Infinite K] [NeZero (2:K)] (A : Mat K 6) (sym : A.IsSymm)
    (invertible : IsUnit A) (B : Fin 6 → Poly K 2) (rank : 2 ≤ finrank K (Submodule.span K (Set.range B))) :
    dimAtMost {v | v∈orthogonalFrequencySpace A B ∧ quad A v=0} 3 := by
  let W := orthogonalFrequencySpace A B
  have size := orthogonalFrequencySpace_finrank A invertible B rank
  by_cases small : finrank K W≤3
  · apply dimAtMost_of_affineDim_le
    apply (affineDim_mono (show {v | v∈W ∧ quad A v=0} ⊆ (W : Set (Vec K 6)) from fun _ hv ↦ hv.1)).trans
    rw [subspace_affineDim]
    exact_mod_cast small
  apply affineFibre_properPolynomial {v | v∈W ∧ quad A v=0} 0 W (d:=3) size
    (fun v hv ↦ by simpa using hv.1) (flagFrameQuadric A) (fun v hv ↦ (flagFrameQuadric_eval A v).trans hv.2)
  by_contra! van
  have bound := isotropicSpace_radical_dimension A sym W (fun v hv ↦ by simpa [flagFrameQuadric_eval] using van v hv)
  have ker : A.mulVecLin.ker=⊥ := LinearMap.ker_eq_bot.mpr (Matrix.mulVec_injective_iff_isUnit.mpr invertible)
  rw [ker,inf_bot_eq,finrank_bot] at bound
  omega

end DimensionGrowth.NineRegular
