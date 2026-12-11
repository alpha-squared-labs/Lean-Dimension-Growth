/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FourOutputs.FourTernarySingularCentrePencil
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseQuadricImageRelation
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryBaseFreeCoordinates
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldQuadricImageFactors
import Mathlib.Algebra.MvPolynomial.Funext

/-! A fixed binary zero block of the projection centre identifies three
independent original output combinations on the projected Veronese. Their
conic relation passes from the ternary section to the full four-variable
quadrics by equality of their polynomial relations. -/
public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k] [IsAlgClosed k]

theorem fourTernary_singularCentre_binarySquare (M : NormalForms k 4 4) (T : NormalForms k 3 4)
    (ident : ∀ R : Poly k 4,aeval T.outputs R=0 ↔ aeval M.outputs R=0)
    (L : Vec k 6 →ₗ[k] Vec k 4) (onto : Function.Surjective L) (values : ∀ x,L (sixTernarySquare x)=T.mapValue x)
    (P : Mat k 3) (i : Fin 3) (unit : IsUnit P) (ne : i≠2) (block : ∀ c∈L.ker,
      let D:=P*sixTernarySymmetric c*Pᵀ
      D i i=0 ∧ D i 2=0 ∧ D 2 2=0) : M.hasBinarySquareOutputs := by
  let blockRead : Mat k 3 →ₗ[k] Vec k 3 := {
    toFun := fun A ↦ ![A i i,A i 2,A 2 2]
    map_add' := fun x y ↦ by funext j;fin_cases j <;> rfl
    map_smul' := fun s x ↦ by funext j;fin_cases j <;> rfl }
  let J := blockRead.comp (centreCongruence P)
  have formula (A : Mat k 3) : blockRead A=![A i i,A i 2,A 2 2] := by funext j;fin_cases j <;> rfl
  obtain ⟨R,right⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  let D := J.comp R
  have induced (z : Vec k 6) : D (L z)=J z := by
    have mem : R (L z)-z∈L.ker := by
      rw [LinearMap.mem_ker,map_sub,show L (R (L z))=L z from DFunLike.congr_fun right _,sub_self]
    obtain ⟨a,b,c⟩ := block _ mem
    have zero : J (R (L z)-z)=0 := by
      rw [show J (R (L z)-z)=blockRead (centreCongruence P (R (L z)-z)) from rfl,formula]
      funext j;fin_cases j <;> assumption
    exact sub_eq_zero.mp ((J.map_sub ..).symm.trans zero)
  have val (z : Vec k 3) : D (T.mapValue z)=![(P *ᵥ z) i^2,(P *ᵥ z) i*(P *ᵥ z) 2,(P *ᵥ z) 2^2] := by
    rw [←values,induced]
    change blockRead (P*sixTernarySymmetric (sixTernarySquare z)*Pᵀ)=_
    rw [formula,sixTernarySymmetric_square,mul_vecMulVec,vecMulVec_mul,vecMul_transpose]
    simp only [vecMulVec_apply,pow_two]
  have reach (r t : k) : ∃ z : Vec k 3,D (T.mapValue z)=![r^2,r*t,t^2] := by
    obtain ⟨z,hz⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr unit) (fun j ↦ if j=i then r else if j=2 then t else 0)
    exact ⟨z,by rw [val,hz];simp [ne.symm]⟩
  let c := D.toMatrix'.row
  have coords (z : Vec k 4) (j : Fin 3) : c j ⬝ᵥ z=D z j := congrFun (D.toMatrix'_mulVec z) j
  have li : LinearIndependent k c := Fintype.linearIndependent_iff.mpr (by
    intro a zero j
    have test (r t : k) : a 0*r^2+a 1*(r*t)+a 2*t^2=0 := by
      obtain ⟨z,hz⟩ := reach r t
      have eq := congrArg (fun w : Vec k 4 ↦ w ⬝ᵥ T.mapValue z) zero
      change (∑ j,a j • c j) ⬝ᵥ T.mapValue z=0 ⬝ᵥ T.mapValue z at eq
      rw [sum_dotProduct] at eq
      simp only [smul_dotProduct,smul_eq_mul,coords,hz,zero_dotProduct,Fin.sum_univ_three] at eq
      exact eq
    have a₀ := test 1 0
    have a₂ := test 0 1
    have a₁ := test 1 1
    fin_cases j <;> simp_all)
  let G : Poly k 4 := linForm (c 0)*linForm (c 2)-(linForm (c 1))^2
  have eqT : aeval T.outputs G=0 := by
    apply MvPolynomial.funext
    intro x
    change aeval (R:=k) x (aeval T.outputs G)=_
    rw [comp_aeval_apply,map_zero]
    change aeval (R:=k) (T.mapValue x) G=0
    have read (j) : aeval (R:=k) (T.mapValue x) (linForm (c j))=D (T.mapValue x) j := by
      rw [←coords];simp [linForm,dotProduct]
    simp only [G,map_sub,map_mul,map_pow,read,val]
    change (P *ᵥ x) i^2*(P *ᵥ x) 2^2-((P *ᵥ x) i*(P *ᵥ x) 2)^2=0
    ring
  let Q := Fintype.linearCombination k M.outputs ∘ c
  have quad (j) : (Q j).IsHomogeneous 2 := by
    change (∑ t,c j t • M.outputs t).IsHomogeneous 2
    exact (homogeneousSubmodule (Fin 4) k 2).sum_mem fun t _ ↦ (homogeneousSubmodule (Fin 4) k 2).smul_mem _ (M.quadratic t)
  have lift (j) : aeval M.outputs (linForm (c j))=Q j := by
    simp [Q,linForm,Fintype.linearCombination_apply,smul_eq_C_mul,algebraMap_eq]
  have eqM := (ident G).mp eqT
  simp only [G,map_sub,map_mul,map_pow,lift,sub_eq_zero] at eqM
  obtain ⟨s,a,b,ns,ha,hb,h₀,h₁,h₂⟩ := threeQuadrics_coneFactors Q quad
    (li.map' _ (LinearMap.ker_eq_bot.mpr M.independent.fintypeLinearCombination_injective)) eqM
  exact ⟨c,s,a,b,li,ns,ha,hb,h₀,h₁,h₂⟩

end DimensionGrowth
