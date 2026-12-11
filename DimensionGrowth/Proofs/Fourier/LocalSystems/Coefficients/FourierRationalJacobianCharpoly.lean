/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Ramification.FourierCurveRationalTateTrace
import all StacksFrontier.AlgebraicGeometry.PicardScheme.CurvePicard.JacobianTrace

/-! The full rational characteristic polynomial on the original Picard Tate
module, common to all primes invertible on the smooth proper curve. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.PicardFunctor Polynomial
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
namespace DimensionGrowth.Fourier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u

/-- Pullback on the degree-zero Picard group has a single rational Tate
characteristic polynomial in every invertible residue characteristic. -/
theorem exists_rationalJacobianCharpoly {k : Type u} [Field k] [IsAlgClosed k] {C : Scheme.{u}}
    (f : C ⟶ Spec (.of k)) [IsCurve k f] [Smooth f] [IsProper f]
    (t : topologicalKrullDim C ≤ 1) (φ : C ⟶ C) (w : φ ≫ f = f) :
    ∃ P : ℚ[X], ∀ (ℓ : ℕ) [Fact ℓ.Prime] (h : IsUnit (ℓ : k)),
      letI := (CurveGraph.module_free_finite_tateModule_picardDegreeZero f t ℓ h).1
      letI := (CurveGraph.module_free_finite_tateModule_picardDegreeZero f t ℓ h).2
      (LinearMap.charpoly (Stacks.AbelianGroup.tateModuleMap ℓ
        (CurveGraph.picardDegreeZeroPullback f t φ w))).map PadicInt.Coe.ringHom =
        P.map (algebraMap ℚ ℚ_[ℓ]) := by
  let S₀ : Set Scheme.{u} := insert C {Spec (.of k)}
  have : Small.{u} S₀ := by dsimp [S₀]; infer_instance
  obtain ⟨B,hB⟩ := BigFppfSite.exists_containing S₀
  have hX : B.Contains C := hB C (by simp [S₀])
  have hk : B.Contains (Spec (.of k)) := hB _ (by simp [S₀])
  let f' : B.obj hX ⟶ B.obj hk := ObjectProperty.homMk f
  have : IsCurve k (B.inclusion.map f') := ‹IsCurve k f›
  have : Smooth (B.inclusion.map f') := ‹Smooth f›
  have : IsProper (B.inclusion.map f') := ‹IsProper f›
  have : IsIntegral C := (‹IsCurve k f›).toIsIntegral
  have : IrreducibleSpace C := irreducibleSpace_of_isIntegral C
  have : GeometricallyIrreducible (B.inclusion.map f') :=
    geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed k C f
  have : IsProjectiveVariety k (B.inclusion.map f') :=
    (isProjectiveVariety_iff_isProjectiveMorphism k f).2 (isProjectiveMorphism_of_isProper_of_isCurve k f)
  obtain ⟨σ,hσ⟩ := Stacks.RigidifiedPicard.exists_section_of_smooth_of_isSepClosed k f
  have := Stacks.RigidifiedPicard.isRepresentable_picardFunctor_of_isSepClosed k B hX hk f'
    (isProjectiveMorphism_of_isProper_of_isCurve k f)
  have := isAbelianVariety_jacobian B hX hk f' σ hσ
  let J := (jacobianGrp B hX hk f' σ hσ).X
  let α := jacobianPullback B hX hk f' φ w σ hσ
  refine ⟨Stacks.Groupoids.endCharPoly J α,?_⟩
  intro ℓ hp hℓ
  have := (CurveGraph.module_free_finite_tateModule_picardDegreeZero f t ℓ hℓ).1
  have := (CurveGraph.module_free_finite_tateModule_picardDegreeZero f t ℓ hℓ).2
  have := Stacks.Groupoids.module_free_tateModule J ℓ hℓ
  have := Stacks.Groupoids.module_finite_tateModule J ℓ hℓ
  set E := jacobianPointsAddEquiv B hX hk f' σ hσ t
  set p := AlgebraicGeometry.CurveGraph.picardDegreeZeroPullback (B.inclusion.map f') t φ w
  let eT : Stacks.AbelianGroup.tateModule
      (Additive (𝟙_ (Over (Spec (.of k))) ⟶ (jacobianGrp B hX hk f' σ hσ).X)) ℓ ≃ₗ[ℤ_[ℓ]]
      Stacks.AbelianGroup.tateModule (picardDegreeZero k (B.inclusion.map f') t) ℓ :=
    LinearEquiv.ofLinearMap (Stacks.AbelianGroup.tateModuleMap ℓ E.toAddMonoidHom)
    (Stacks.AbelianGroup.tateModuleMap ℓ E.symm.toAddMonoidHom)
    (tateModuleMap_comp_eq_id ℓ _ _ (by ext; simp))
    (tateModuleMap_comp_eq_id ℓ _ _ (by ext; simp))
  have key : Stacks.Groupoids.tateModuleMap ℓ (jacobianPullback B hX hk f' φ w σ hσ) =
      eT.symm.conj (Stacks.AbelianGroup.tateModuleMap ℓ p) := by
    refine LinearMap.ext fun x => Stacks.AbelianGroup.tateModule_ext fun n => ?_
    rw [LinearEquiv.conj_apply, Stacks.Groupoids.tateModuleMap_seq]
    change _ = E.symm (p (E ((x : ℕ → _) n)))
    rw [AddEquiv.eq_symm_apply, jacobianPointsAddEquiv_jacobianPullback B hX hk f' φ w σ hσ t]
    rfl
  have := (CurveGraph.module_free_finite_tateModule_picardDegreeZero (B.inclusion.map f') t ℓ hℓ).1
  have := (CurveGraph.module_free_finite_tateModule_picardDegreeZero (B.inclusion.map f') t ℓ hℓ).2
  have eq := Stacks.Groupoids.charpoly_tateModuleMap J ℓ α hℓ
  change (LinearMap.charpoly (Stacks.Groupoids.tateModuleMap ℓ
    (jacobianPullback B hX hk f' φ w σ hσ))).map PadicInt.Coe.ringHom = _ at eq
  rwa [key,LinearEquiv.charpoly_conj] at eq
end DimensionGrowth.Fourier
