/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarPlanePairDescent
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarGeometricPlanePair
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryResidueModel

/-! A ten-coordinate geometric presentation at a good prime supplies
the marked ground-field model used by the original box estimates. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.SixPolarBinaryModel

/-- Scalar descent of the original intersection and span works whether
Frobenius fixes or exchanges the two planes of the residue equation. -/
theorem geometricPlanePair_residuePlanePair {k : Type} [Field k] [IsGalois k (Alg k)]
    [NeZero (2:Alg k)] {F : Poly k 10} (pair : GeometricPlanePair F) : residuePlanePair F := by
  obtain ⟨M,L,onto,form,gen,V,sv,ri,rd⟩ := pair
  have dims : finrank (Alg k) (Vec (Alg k) 10)=finrank (Alg k) (Vec (Alg k) 6 × Vec (Alg k) 4) := by
    rw [finrank_prod,finrank_fin_fun,finrank_fin_fun,finrank_fin_fun]
  let T := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mpr onto,onto⟩
  let E : Endpoint k 10 6 4 := ⟨F,Set.univ,Set.univ,T,M.outputs,M.quadratic,M.residual,M.cubic,
    fun _ ↦ Iff.rfl,fun _ _ ↦ Iff.rfl,form⟩
  obtain ⟨infimum,hull⟩ := sixPolar_planePair_descend E M.independent gen V sv ri rd
  let idMap := LinearMap.id (R:=k) (M:=Vec k 10)
  have axes (i) : linearPullback idMap (X i)=X i := by
    simp [idMap,linearPullback,linForm,LinearMap.toMatrix'_apply,Pi.single_apply,ite_mul]
  have identity (H : Poly k 10) : linearPullback idMap H=H := by
    induction H using MvPolynomial.induction_on with
    | C a => simp [linearPullback]
    | add f g hf hg => rw [map_add,hf,hg]
    | mul_X f i hf => rw [map_mul,hf,axes]
  refine ⟨idMap,E,M.independent,Function.surjective_id,(identity F).symm,gen,V,_,_,sv,infimum,hull,?_,?_⟩
  · rw [←baseSpace_finrank,infimum];exact ri
  · rw [←baseSpace_finrank,hull];exact rd

end DimensionGrowth.SixPolarBinaryModel
