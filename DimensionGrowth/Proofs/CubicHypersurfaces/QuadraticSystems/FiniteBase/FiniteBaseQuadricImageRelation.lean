/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseQuadricRulingOrdinary
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineSmoothImageExclusion
import DimensionGrowth.Proofs.QuadraticForms.Pencils.IsotropicPencils.IsotropicPencilSmoothImage
import all DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldQuadricImageFactors
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseOutputChange
import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalCubicMatrixGraph
import Mathlib.Algebra.MvPolynomial.Funext

/-! In characteristic zero an irreducible quadratic equation among four
finite-base outputs is singular. A smooth quadric would put the two
linear equations of a factor pair into their common base. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.FiniteBaseQuadricRuling
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] (M : NormalForms k 4 4)

private theorem singular_relation (finite : M.base.Finite) {P : Poly k 4} (hom : P.IsHomogeneous 2)
    (rel : aeval M.outputs P=0) : (quadricHessian k 4 P).det=0 := by
  by_contra smooth
  obtain ⟨e,std⟩ := quadric_equivalentSegre hom smooth
  let A := e.toLinearMap.toMatrix'
  have sur : Function.Surjective A.mulVec := fun y ↦ by
    obtain ⟨x,rfl⟩ := e.surjective y
    exact ⟨x,e.toLinearMap.toMatrix'_mulVec x⟩
  have det : IsUnit Aᵀ.det := by rw [det_transpose];exact (mulVec_surjective_iff_isUnit.mp sur).map detMonoidHom
  obtain ⟨N,_,values,_⟩ := M.changeBlocks Aᵀ 0 1 det (by simp)
  have read (x) : N.mapValue x=e (M.mapValue x) := by simpa [A] using values x
  have segre : N.outputs 0*N.outputs 3=N.outputs 1*N.outputs 2 := by
    apply MvPolynomial.funext
    intro x
    have test := congrArg (aeval (R:=k) x) rel
    rw [comp_aeval_apply,map_zero] at test
    have van : eval (M.mapValue x) P=0 := test
    rw [std,sub_eq_zero,←read] at van
    exact (map_mul ..).trans (van.trans (map_mul ..).symm)
  obtain ⟨a,b,c,d,ha,hb,_,_,q₀,q₁,q₂,q₃⟩ := fourQuadrics_segreFactors N.outputs N.quadratic N.independent segre
  let T : Vec k 4 →ₗ[k] Vec k 2 := LinearMap.pi ![linearFormEvaluation ha,linearFormEvaluation hb]
  have sub : (T.ker : Set (Vec k 4))⊆M.fiber 0 := by
    intro x hx
    change M.mapValue x=0
    apply e.map_eq_zero_iff.mp
    rw [←read]
    have az : eval x a=0 := congrFun (LinearMap.mem_ker.mp hx) 0
    have bz : eval x b=0 := congrFun (LinearMap.mem_ker.mp hx) 1
    funext i
    fin_cases i <;> simp [NormalForms.mapValue,q₀,q₁,q₂,q₃,az,bz]
  have rk := T.finrank_range_add_finrank_ker
  have cap := Submodule.finrank_le T.range
  rw [finrank_fin_fun] at rk cap
  have dim := (affineDim_mono sub).trans (affineDim_le_of_dimAtMost (normalForms_finiteBase_zeroFiber_dimAtMost M finite))
  rw [subspace_affineDim] at dim
  have low : finrank k T.ker≤1 := by exact_mod_cast dim
  omega

/-- The hypothesis used by the nonopposite ruling proof follows from
the actual quadratic image equation of the independent original outputs. -/
theorem binarySquare_of_quadricRelation (finite : M.base.Finite) {P : Poly k 4}
    (hom : P.IsHomogeneous 2) (irr : Irreducible P) (rel : aeval M.outputs P=0) : M.hasBinarySquareOutputs := by
  have cone : ¬M.noConeRelation := fun no ↦ M.noConeRelation_quadric_smooth no hom irr rel (singular_relation M finite hom rel)
  unfold NormalForms.noConeRelation at cone
  push Not at cone
  obtain ⟨c,li,eq⟩ := cone
  let Q := Fintype.linearCombination k M.outputs ∘ c
  have ind : LinearIndependent k Q := li.map' _ (LinearMap.ker_eq_bot.mpr M.independent.fintypeLinearCombination_injective)
  have quad (i) : (Q i).IsHomogeneous 2 := by
    change (∑ j,c i j • M.outputs j).IsHomogeneous 2
    exact (homogeneousSubmodule (Fin 4) k 2).sum_mem fun j _ ↦ (homogeneousSubmodule (Fin 4) k 2).smul_mem _ (M.quadratic j)
  obtain ⟨s,a,b,ns,ha,hb,h₀,h₁,h₂⟩ := threeQuadrics_coneFactors Q quad ind (Classical.byContradiction eq)
  exact ⟨c,s,a,b,li,ns,ha,hb,h₀,h₁,h₂⟩

end DimensionGrowth.FiniteBaseQuadricRuling
