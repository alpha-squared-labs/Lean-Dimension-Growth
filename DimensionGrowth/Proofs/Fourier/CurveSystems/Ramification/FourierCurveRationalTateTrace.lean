/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import StacksFrontier.AlgebraicGeometry.PicardScheme.CurvePicard.JacobianTrace
public import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianVariety.CharPoly

/-! The trace of every geometric endomorphism on the Jacobian Tate module
used to compare finite H¹ layers is rational. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.PicardFunctor
open scoped CategoryTheory.MonObj
namespace DimensionGrowth.Fourier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
set_option maxHeartbeats 900000 in
/-- Finite order of a geometric endomorphism descends to the Tate lattice of its degree-zero Picard group. -/
theorem jacobianTateMap_pow_eq_one {k : Type u} [Field k] {C : Scheme.{u}} (f : C ⟶ Spec (.of k))
    [IsCurve k f] [IsProper f] (t : topologicalKrullDim C ≤ 1)
    (φ : C ⟶ C) (w : φ ≫ f = f) (ℓ : ℕ) [Fact ℓ.Prime] {n : ℕ} (order : (CategoryTheory.End.of φ)^n = 1) :
    (Stacks.AbelianGroup.tateModuleMap ℓ (CurveGraph.picardDegreeZeroPullback f t φ w))^n = 1 := by
  let b := CategoryTheory.End.of φ
  have base (a : ℕ) : (b^a).asHom ≫ f = f := by
    induction a with
    | zero => exact Category.id_comp _
    | succ a ih => rw [pow_succ,CategoryTheory.End.mul_asHom,Category.assoc,ih]; exact w
  let P (a : ℕ) := CurveGraph.picardDegreeZeroPullback f t (b^a).asHom (base a)
  have pid : P 0 = AddMonoidHom.id _ := by
    ext x
    change AlgebraicGeometry.schemePicardPullbackHom (𝟙 C) x.val = x.val
    obtain ⟨y,e⟩ := (Stacks.GluePicard.picardModelAddEquiv C.toRingedSpace).surjective x.val
    rw [← e,schemePicardPullbackHom_picardModelAddEquiv,Stacks.Picard.schemePullbackClass_id]
  have psucc (a : ℕ) : P (a+1) = (CurveGraph.picardDegreeZeroPullback f t φ w).comp (P a) := by
    ext x
    change schemePicardPullbackHom (b^(a+1)).asHom x.val = schemePicardPullbackHom φ (schemePicardPullbackHom (b^a).asHom x.val)
    obtain ⟨y,e⟩ := (Stacks.GluePicard.picardModelAddEquiv C.toRingedSpace).surjective x.val
    rw [← e,pow_succ,CategoryTheory.End.mul_asHom,schemePicardPullbackHom_picardModelAddEquiv,
      ← Stacks.Picard.schemePullbackClass_comp,schemePicardPullbackHom_picardModelAddEquiv,
      schemePicardPullbackHom_picardModelAddEquiv]
  have power (a : ℕ) : (Stacks.AbelianGroup.tateModuleMap ℓ (CurveGraph.picardDegreeZeroPullback f t φ w))^a =
      Stacks.AbelianGroup.tateModuleMap ℓ (P a) := by
    induction a with
    | zero => rw [pow_zero,pid,Stacks.AbelianGroup.tateModuleMap_id]; rfl
    | succ a ih => rw [pow_succ',ih,psucc,Stacks.AbelianGroup.tateModuleMap_comp]; rfl
  have endid : P n = P 0 := by
    have o : b^n = b^0 := order.trans (pow_zero b).symm
    ext x
    change schemePicardPullbackHom (b^n).asHom x.val = schemePicardPullbackHom (b^0).asHom x.val
    rw [o]
  rw [power,endid,pid,Stacks.AbelianGroup.tateModuleMap_id]
  rfl

/-- The same rational number gives the trace at every invertible prime. -/
theorem exists_rationalJacobianTrace {k : Type u} [Field k] [IsAlgClosed k] {C : Scheme.{u}}
    (f : C ⟶ Spec (.of k)) [IsCurve k f] [Smooth f] [IsProper f]
    (t : topologicalKrullDim C ≤ 1) (φ : C ⟶ C) (w : φ ≫ f = f) :
    ∃ q : ℚ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], IsUnit (ℓ : k) →
      (CurveGraph.jacobianTateTrace f t φ w ℓ : ℚ_[ℓ]) = (q : ℚ_[ℓ]) := by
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
  refine ⟨Stacks.Groupoids.abelianVarietyTrace J α,?_⟩
  intro ℓ hp hℓ
  have eq := trace_tateModuleMap_jacobianPullback B hX hk f' φ w σ hσ t ℓ
  exact (congrArg (fun z : ℤ_[ℓ] ↦ (z : ℚ_[ℓ])) eq.symm).trans
    (Stacks.Groupoids.trace_tateModuleMap_eq_abelianVarietyTrace J ℓ α hℓ)
end DimensionGrowth.Fourier
