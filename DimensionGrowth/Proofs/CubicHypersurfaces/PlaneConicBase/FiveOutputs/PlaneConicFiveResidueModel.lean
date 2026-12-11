/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveSingleTransform
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeNormalResidueQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.GenericallyFiniteNormalVertex
import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveModel
import Mathlib.Algebra.MvPolynomial.Funext

/-! Passage from a marked plane conic over the algebraic closure to
its actual nine-variable quotient over the finite residue field. -/
public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n r : ℕ}

/-- Over any infinite field of odd characteristic, both normal and coefficient
changes give a polynomial normal system with the marked standard outputs. -/
theorem planeConicFive_standardModel [Infinite k] [NeZero (2:k)] (F : Poly k n)
    (M : NormalForms k 4 5) (model : M.hasModel F) (marked : M.vanishesOnPlaneConic r) :
    ∃ (N : NormalForms k 4 5) (A : Mat k 3), N.hasModel F ∧ A.IsSymm ∧ r≤A.rank ∧
      ∀ z,N.mapValue z=planeConicFiveValues A z := by
  obtain ⟨J,A,inj,sym,rank,plane⟩ := marked
  obtain ⟨e,T,_,change⟩ := planeConicFive_markedCoordinates_of_infinite M J A inj plane
  let P := Fintype.linearCombination k M.outputs
  let V := (linearPullback e.toLinearMap).toLinearMap.comp P
  have iv : Function.Injective V := by
    intro a b eq
    apply M.independent.fintypeLinearCombination_injective
    apply MvPolynomial.funext
    intro y
    obtain ⟨x,rfl⟩ := e.surjective y
    exact (eval_linearPullback e.toLinearMap x (P a)).symm.trans
      ((congrArg (eval x) eq).trans (eval_linearPullback e.toLinearMap x (P b)))
  let Q (i : Fin 5) := V (T.symm (Pi.single i 1))
  have independent : LinearIndependent k Q := by
    simpa only [Q,Function.comp_def,Pi.basisFun_apply,LinearEquiv.coe_toLinearMap] using
      (((Pi.basisFun k (Fin 5)).linearIndependent.map' T.symm.toLinearMap
        (LinearMap.ker_eq_bot.mpr T.symm.injective)).map' V (LinearMap.ker_eq_bot.mpr iv))
  have hq (i : Fin 5) : (Q i).IsHomogeneous 2 := by
    apply homogeneous_linearPullback
    exact (homogeneousSubmodule (Fin 4) k 2).sum_mem fun j _ ↦
      (homogeneousSubmodule (Fin 4) k 2).smul_mem _ (M.quadratic j)
  let N : NormalForms k 4 5 := ⟨Q,hq,independent,linearPullback e.toLinearMap M.residual,
    homogeneous_linearPullback e.toLinearMap M.cubic⟩
  have outputs (z) : N.mapValue z=planeConicFiveValues A z := by
    funext i
    change eval z (linearPullback e.toLinearMap (P (T.symm (Pi.single i 1))))=_
    rw [eval_linearPullback]
    have value := change z (T.symm (Pi.single i 1))
    simpa [P,Fintype.linearCombination_apply,smul_eq_C_mul,dot,NormalForms.mapValue,Pi.single_apply] using value
  obtain ⟨L,sur,form⟩ := planeConicFive_framePresentation F M model A e T change
  refine ⟨N,A,⟨L,sur,?_⟩,sym,rank,outputs⟩
  intro x
  change eval x F=dot (L x).1 (N.mapValue (L x).2)+eval (L x).2 N.residual
  rw [outputs];exact form x

/-- The standard five outputs are generically finite, by the two-point
bound on the open where the square of the first normal coordinate is nonzero. -/
theorem planeConicFive_genericallyFinite (M : NormalForms k 4 5) (A : Mat k 3)
    (outputs : ∀ x,M.mapValue x=planeConicFiveValues A x) : M.genericallyFinite := by
  let i := (0 : Fin 4).succ
  refine ⟨X i,⟨Pi.single 0 1,?_⟩,?_⟩
  · rw [eval_X,outputs];simp [i,planeConicFiveValues]
  · intro w good
    rw [eval_X] at good
    apply (planeConicFive_openFibre_finite A w).subset
    intro x hx
    change M.mapValue x=w at hx
    rw [outputs] at hx
    refine ⟨fun h ↦ good ?_,hx⟩
    rw [←hx];simp [i,planeConicFiveValues,h]

/-- The original residue-field quotient has nine effective variables, and
the standard marked coordinates are needed only over its algebraic closure. -/
theorem planeConicFive_residueQuotient [Fintype k] (F : Poly k n)
    (char : 3<ringChar k) (geo : geoForm 3 F)
    (marked : geomNormal F 4 5 (fun M ↦ M.vanishesOnPlaneConic r)) :
    effective F=9 ∧ ∃ (G : Poly k 9) (L : Vec k n →ₗ[k] Vec k 9),
      Function.Surjective L ∧ F=linearPullback L G ∧ geoForm 3 G ∧ effective G=9 ∧
      geomNormal G 4 5 (fun M ↦ ∃ A : Mat (Alg k) 3, A.IsSymm ∧ r≤A.rank ∧
        ∀ z,M.mapValue z=planeConicFiveValues A z) := by
  have odd : (2:k)≠0 := Ring.two_ne_zero (by omega)
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr odd⟩
  obtain ⟨M,model,plane⟩ := marked
  obtain ⟨N,A,pres,sym,rank,out⟩ := planeConicFive_standardModel _ M model plane
  let P := fun M : NormalForms (Alg k) 4 5 ↦ ∃ A : Mat (Alg k) 3,A.IsSymm ∧ r≤A.rank ∧
    ∀ z,M.mapValue z=planeConicFiveValues A z
  have essential (V : NormalForms (Alg k) 4 5) (W : Poly (Alg k) 9) (std : P V)
      (form : V.hasModel W) (hom : W.IsHomogeneous 3) : effective W=9 := by
    obtain ⟨A,_,_,outputs⟩ := std
    exact V.genericallyFinite_effective form (planeConicFive_genericallyFinite V A outputs) hom
  obtain ⟨eff,G,L,onto,eq,geoG,modelG⟩ := normalForms_residueQuotient P essential char geo ⟨N,pres,A,sym,rank,out⟩
  refine ⟨eff,G,L,onto,eq,geoG,?_,modelG⟩
  obtain ⟨V,form,std⟩ := modelG
  exact (effective_baseChange (E:=Alg k) G).symm.trans (essential V _ std form (geoG.1.map _))

end DimensionGrowth
