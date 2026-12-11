/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreCentreFibres
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.RankStrata.RankOneSectionTrilinear
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreSingleIncidence
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineOppositeDisplacements
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.RankStrata.RankOneSingularHessians
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOppositeBounds
import Mathlib.Algebra.MvPolynomial.Funext

/-! Displacement ranks for the Segre normal map in the eight-variable endpoint estimates and the
count for four normal variables with positive-dimensional base. The same minors work with any
residual cubic in the four normal coordinates. The codimensions refer to the original eight
coordinates. -/

public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k]

/-- The determinant presentation with trace normal of rank one supplies
four independent Segre quadrics with zero residual cubic. -/
theorem rankOneSection_segreNormal {n : ℕ} {F : Poly k n} (model : determinantSection F 1) :
    ∃ M : NormalForms k 4 4, M.hasModel F ∧ (∀ x,M.mapValue x=segreFourValues x) ∧ M.residual=0 := by
  let M : NormalForms k 4 4 := {
    outputs := segrePolynomial k
    quadratic := fun i ↦ by fin_cases i <;> exact (isHomogeneous_X _ _).mul (isHomogeneous_X _ _)
    independent := by
      apply Fintype.linearIndependent_iff.mpr
      intro c rel i
      have atPoint (x : Vec k 4) : ∑ j,c j*segreFourValues x j=0 := by
        simpa only [smul_eq_C_mul,map_sum,map_mul,eval_C,segrePolynomial_eval,map_zero]
          using congrArg (eval x) rel
      fin_cases i
      · simpa [segreFourValues,Fin.sum_univ_four] using atPoint ![1,0,1,0]
      · simpa [segreFourValues,Fin.sum_univ_four] using atPoint ![1,0,0,1]
      · simpa [segreFourValues,Fin.sum_univ_four] using atPoint ![0,1,1,0]
      · simpa [segreFourValues,Fin.sum_univ_four] using atPoint ![0,1,0,1]
    residual := 0
    cubic := isHomogeneous_zero _ _ _ }
  have tensor (x) : M.mapValue x=segreFourValues x := funext (segrePolynomial_eval x)
  obtain ⟨L,onto,form⟩ := determinantSection_rankOne_trilinear model
  exact ⟨M,⟨L,onto,fun x ↦ by simpa [tensor,M] using form x⟩,tensor,rfl⟩

private theorem segreFour_jacobian [Infinite k] (M : NormalForms k 4 4)
    (tensor : ∀ x,M.mapValue x=segreFourValues x) (p : Vec k 4) :
    jacobian M.outputs p =
      !![p 2,0,p 0,0; p 3,0,0,p 0; 0,p 2,p 1,0; 0,p 3,0,p 1] := by
  have eq : M.outputs=segrePolynomial k := by
    funext i
    exact MvPolynomial.funext fun x ↦ (congrFun (tensor x) i).trans (segrePolynomial_eval x i).symm
  rw [eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [jacobian,segrePolynomial,Derivation.leibniz,pderiv_X,smul_eq_mul]

/-- Outside the origin the Segre differential has rank at least two.
Outside the two binary axes it has rank at least three. -/
theorem segreFour_lowJacobian [Infinite k] (M : NormalForms k 4 4)
    (tensor : ∀ x,M.mapValue x=segreFourValues x) (p : Vec k 4) :
    ((jacobian M.outputs p).rank≤1 → p=0) ∧
    ((jacobian M.outputs p).rank≤2 → segreFourValues p=0) := by
  let J := jacobian M.outputs p
  have entries := segreFour_jacobian M tensor p
  change J=_ at entries
  constructor
  · intro low
    have minor := twoRowMinorsZero_of_rank low
    change twoRowMinorsZero J at minor
    have a := minor 0 1 2 3
    have b := minor 2 3 2 3
    have c := minor 0 2 0 1
    have d := minor 1 3 0 1
    simp [entries] at a b c d
    funext i
    fin_cases i <;> assumption
  · intro low
    have minor (r s : Fin 3 → Fin 4) : (J.submatrix r s).det=0 := by
      by_contra nz
      have cap := (J.rank_submatrix_le r s).trans low
      rw [rank_of_det_ne_zero nz,Fintype.card_fin] at cap
      omega
    have ac := minor ![0,1,2] ![1,2,3]
    have ad := minor ![0,1,3] ![1,2,3]
    have bc := minor ![0,2,3] ![0,2,3]
    have bd := minor ![1,2,3] ![0,2,3]
    rw [det_fin_three] at ac ad bc bd
    simp [submatrix_apply,entries,mul_eq_zero] at ac ad bc bd
    funext i
    fin_cases i <;> simp [segreFourValues,mul_eq_zero] <;> tauto

/-- For the original cubic, Hessian rank at most two costs four
displacement conditions. Rank at most four costs two. -/
theorem segreFour_displacementRanks [IsAlgClosed k] {F : Poly k 8} (hom : F.IsHomogeneous 3)
    (M : NormalForms k 4 4) (model : M.hasModel F) (tensor : ∀ x,M.mapValue x=segreFourValues x) :
    codimAtLeast {h | (hessian F h).rank≤2} 4 ∧ codimAtLeast {h | (hessian F h).rank≤4} 2 := by
  obtain ⟨L,onto,form⟩ := model
  have dim : finrank k (Vec k 8)=finrank k (Vec k 4 × Vec k 4) := by simp [finrank_prod]
  let e := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr onto,onto⟩
  let N := (LinearMap.snd k (Vec k 4) (Vec k 4)).comp L
  have sur : Function.Surjective N := fun v ↦ ⟨e.symm (0,v),congrArg Prod.snd (e.apply_symm_apply _)⟩
  have cross (h) : 2*(jacobian M.outputs (N h)).rank≤(hessian F h).rank :=
    normalModel_displacementCrossRank M F hom e form h
  have point : codimAtLeast ({0} : Set (Vec k 4)) 4 :=
    Or.inr ⟨le_rfl,affineDim_le_of_dimAtMost (dimAtMost_zero_of_finite (Set.finite_singleton _))⟩
  have axes : codimAtLeast {p : Vec k 4 | segreFourValues p=0} 2 :=
    Or.inr ⟨by decide,affineDim_le_of_dimAtMost segreFour_zeroFibre_dimension⟩
  constructor
  · refine codim_subset ?_ (codimAtLeast_surjectivePreimage N sur point) le_rfl
    intro h low
    change (hessian F h).rank≤2 at low
    exact (segreFour_lowJacobian M tensor (N h)).1 (by have := cross h; omega)
  · refine codim_subset ?_ (codimAtLeast_surjectivePreimage N sur axes) le_rfl
    intro h low
    change (hessian F h).rank≤4 at low
    exact (segreFour_lowJacobian M tensor (N h)).2 (by have := cross h; omega)

end DimensionGrowth
