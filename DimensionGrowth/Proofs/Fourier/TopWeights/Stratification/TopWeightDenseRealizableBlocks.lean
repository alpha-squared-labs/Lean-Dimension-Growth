/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightDenseOpenRestriction
public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightSmoothAffineDensePurity
public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightGaloisCoefficientCompanion
public import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightMonodromyCurvePropagation

/-! A real companion on just one nonempty affine open controls every
absolutely irreducible block of the original lisse representation on the
whole smooth geometrically connected base. Radii are embedding-specific. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Matrix Stacks.EtaleCohomology
namespace DimensionGrowth
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 65000

variable {k : Type} [Field k] [Fintype k] {X : Scheme.{0}} [IsAffine X] [ConnectedSpace X]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (d : ℕ) [SmoothOfRelativeDimension d f]
    [ConnectedSpace (pullback f (Spec.algebraMap k (Alg k)) : Scheme.{0})]
    (odd : ringChar k ≠ 2) (x : GeometricPoint X)
    {E : Type} [Field E] [Algebra ℚ_[2] E] [IsGalois ℚ_[2] E] {l r : ℕ}
    (bE : Module.Basis (Fin l) ℚ_[2] E) (ρ : EtaleFundamentalGroup X x →* GL (Fin r) E)
    (ct : Continuous (restrictScalarsRep bE ρ)) (ι : ℚ_[2] →+* ℂ)
    (realizable : DenseOpenIotaRealizable f x ι (restrictScalarsRep bE ρ))
    {L : Type} [Field L] [Algebra ℚ_[2] L] [Algebra E L] [IsScalarTower ℚ_[2] E L]
    [Algebra L ℂ_[2]] [IsScalarTower ℚ_[2] L ℂ_[2]] {s : ℕ} (bL : Module.Basis (Fin s) ℚ_[2] L)
    {J : Type} [Fintype J] (rank : J → ℕ)
    (ξ : (t : J) → EtaleFundamentalGroup X x →* GL (Fin (rank t)) L)
    (blocks : ∀ t, 0 < rank t ∧ Continuous (restrictScalarsRep bL (ξ t)) ∧ IsIrreducibleAfterScalarExtension ℂ_[2] (ξ t))
    (pol : ∀ g, (ρ g).val.charpoly.map (algebraMap E L) = ∏ t, (ξ t g).val.charpoly)
local notation "Fr" y:arg => geometricFrobeniusFamily f x (y)

include d odd ct realizable blocks pol in
/-- A generic real companion of the restriction of scalars determines
the radii on all of X, including the boundary of its domain. -/
theorem characterBlocks_globalRadii_of_denseRealization
    (θ : L →+* ℂ) (agree : ∀ c, θ (algebraMap ℚ_[2] L c) = ι c) (t : J) :
    ∃ β : ℝ, 0 < β ∧ ∀ y z, (((ξ t) (Fr y)).val.charpoly.map θ).IsRoot z →
      ‖z‖ = β^residueDegree f y.val := by
  classical
  obtain ⟨V,aff,ne,conn,u,P,real⟩ := realizable
  have : Smooth f := SmoothOfRelativeDimension.smooth d f
  have : IsIntegral X := Stacks.Chow.isIntegral_of_connectedSpace_of_smooth f
  have : IsNormal X := isNormal_of_smooth_over_field f
  have : IsAffine V.toScheme := aff
  have : SmoothOfRelativeDimension d (V.ι ≫ f) := by
    simpa only [zero_add] using (inferInstance : SmoothOfRelativeDimension (0+d) (V.ι ≫ f))
  have : ConnectedSpace (pullback (V.ι ≫ f) (Spec.algebraMap k (Alg k)) : Scheme.{0}) :=
    smoothOpen_geometricConnected f d V
  have : JacobsonSpace V.toScheme := LocallyOfFiniteType.jacobsonSpace (V.ι ≫ f)
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨v,-,closed⟩ := nonempty_inter_closedPoints (X := V.toScheme) Set.univ_nonempty isOpen_univ.isLocallyClosed
  let a : closedPoints V.toScheme := ⟨v,closed⟩
  let mark : closedPoints X := ⟨V.ι v,V.ι.closedPoints_subset_preimage_closedPoints closed⟩
  let π := (etaleFundamentalGroupMulEquiv P).toMonoidHom.comp (etaleFundamentalGroupMap V.ι u).toMonoidHom
  have cπ : Continuous π := (continuous_etaleFundamentalGroupMulEquiv P).comp (etaleFundamentalGroupMap V.ι u).continuous
  have onto : Function.Surjective π := (etaleFundamentalGroupMulEquiv P).surjective.comp
    (surjective_etaleFundamentalGroupMap_opensι_of_isGeometricallyUnibranch X isGeometricallyUnibranch_of_isNormal V u)
  have irr (j : J) : IsIrreducibleAfterScalarExtension ℂ_[2] ((ξ j).comp π) := by
    intro W hW
    apply (blocks j).2.2 W
    intro g
    obtain ⟨h,rfl⟩ := onto g
    exact hW h
  obtain ⟨m,τ,cτ,all⟩ := coefficientCompanion_of_realizableRestriction bE (V.ι ≫ f) u (ρ.comp π)
    (ct.comp cπ) ι real
  let B := BigEtaleSite.containing V.toScheme
  let V₀ := B.obj V.toScheme (BigEtaleSite.contains_containing _)
  let τ' := (GeneralLinearGroup.map (algebraMap E L)).comp τ
  have cτ' : Continuous (restrictScalarsRep bL τ') := continuous_restrictScalarsRep_map B V₀ u bE bL cτ
  let agrees (h : L →+* ℂ) := ∀ c, h (algebraMap ℚ_[2] L c) = ι c
  have generic (h : L →+* ℂ) (hh : agrees h) : ∃ β : ℝ, 0 < β ∧
      ∀ y : closedPoints X, y.val ∈ V → ∀ z, (((ξ t) (Fr y)).val.charpoly.map h).IsRoot z →
        ‖z‖ = β^residueDegree f y.val := by
    let e := h.comp (algebraMap E L)
    have agreeE (c : ℚ_[2]) : e (algebraMap ℚ_[2] E c) = ι c :=
      (congrArg h (IsScalarTower.algebraMap_apply ℚ_[2] E L c).symm).trans (hh c)
    have realOpen (y : closedPoints V.toScheme) (i : ℕ) :
        let g := geometricFrobeniusFamily (V.ι ≫ f) u y
        h (((∏ j, (ξ j (π g)).val.charpoly) * (τ' g).val.charpoly).coeff i) ∈ Set.range ((↑) : ℝ → ℂ) := by
      let g := geometricFrobeniusFamily (V.ι ≫ f) u y
      change h (((∏ j, (ξ j (π g)).val.charpoly) * (τ' g).val.charpoly).coeff i) ∈ _
      rw [←pol,show (τ' g).val.charpoly = (τ g).val.charpoly.map (algebraMap E L) from Matrix.charpoly_map _ _,
        ←Polynomial.map_mul,Polynomial.coeff_map]
      exact all e agreeE y i
    obtain ⟨β,pos,pure⟩ := irreducibleCoefficientBlocks_globalRadii_of_closedMark (V.ι ≫ f) u odd.symm bL rank
      (fun j ↦ (ξ j).comp π) (fun j ↦ (blocks j).2.1.comp cπ) (fun j ↦ (blocks j).1) irr
      τ' cτ' h realOpen a (hasConnectedMonodromyTestCurves_of_smoothAffine (V.ι ≫ f) d a) t
    exact ⟨β,pos,denseOpen_radiusAtImage f x V u P (ξ t) h β pos pure⟩
  let β (h : L →+* ℂ) := if hh : agrees h then (generic h hh).choose else 1
  have onOpen (h : L →+* ℂ) (hh : agrees h) := (generic h hh).choose_spec
  have pos (h : L →+* ℂ) (hh : agrees h) : 0 < β h := by simpa [β,hh] using (onOpen h hh).1
  refine ⟨β θ,pos θ agree,?_⟩
  refine smoothAffine_coefficientRadii_of_nonemptyOpen f d odd V x bL (ξ t) (blocks t).2.1 (blocks t).1 mark v.property ι β ?_ θ agree
  exact fun h hh ↦ ⟨pos h hh,by simpa [β,show agrees h from hh] using (onOpen h hh).2⟩

end DimensionGrowth
