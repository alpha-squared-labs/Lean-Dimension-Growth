/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightDenseCurveUnitRoots
public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightDenseOpenCurveRadii
public import DimensionGrowth.Proofs.Fourier.TopWeights.Detection.TopWeightDeterminantNormalization

/-! The unit-radius theorem on smooth affine curves extends arithmetic
purity from a nonempty open across a smooth geometrically connected
affine parameter stratum. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Matrix Stacks.EtaleCohomology
namespace DimensionGrowth
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 95000
set_option maxHeartbeats 800000

variable {k : Type} [Field k] [Fintype k] {X : Scheme.{0}} [IsAffine X] [ConnectedSpace X]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (d : ℕ) [SmoothOfRelativeDimension d f]
    [ConnectedSpace (pullback f (Spec.algebraMap k (Alg k)) : Scheme.{0})]
    (odd : ringChar k ≠ 2) (U : X.Opens) (x : GeometricPoint X)
local notation "Fr" y:arg => geometricFrobeniusFamily f x (y)

include d odd in
/-- Every global continuous dyadic representation whose Frobenius roots
on a nonempty open have absolute value one has unit roots on all of X. -/
theorem smoothAffine_unitRoots_of_nonemptyOpen (openHit : (U : Set X).Nonempty) {r : ℕ}
    (ρ : EtaleFundamentalGroup X x →* GL (Fin r) ℚ_[2]) (cont : Continuous ρ) (ι : ℚ_[2] →+* ℂ)
    (onOpen : ∀ y : closedPoints X, y.val ∈ U → ∀ z, ((ρ (Fr y)).val.charpoly.map ι).IsRoot z → ‖z‖ = 1) :
    ∀ y : closedPoints X, ∀ z, ((ρ (Fr y)).val.charpoly.map ι).IsRoot z → ‖z‖ = 1 := by
  have zeros (v : closedPoints X) (mem : v.val ∈ U) : coefficientRootRadiusAt f x ρ ι 0 v := by
    simpa only [coefficientRootRadiusAt,Real.rpow_zero,one_pow] using onOpen v mem
  intro v
  obtain ⟨L,_,_,_,C,aff,noeth,conn,c,ft,qc,sep,sm,_,g,_,y,P,a,b,V,_,affV,av,_,_,openRoots,atPoint⟩ :=
    exists_testCurve_comparing_denseOpenRadii f d U openHit x ρ ι 0 zeros v
  let B := BigEtaleSite.containing C
  let C₀ := B.obj C (BigEtaleSite.contains_containing _)
  let V₀ := B.obj V.toScheme (BigEtaleOver.contains_opens B C₀.property V)
  let j : V₀ ⟶ C₀ := ObjectProperty.homMk V.ι
  have : IsAffine V.toScheme := affV
  have : IsNoetherian V₀.obj := inferInstanceAs (IsNoetherian V.toScheme)
  have : Nonempty V₀.obj := ⟨⟨a.val,av⟩⟩
  have : IsOpenImmersion (B.inclusion.map j) := inferInstanceAs (IsOpenImmersion V.ι)
  have : QuasiCompact (B.inclusion.map j ≫ c) := (quasiCompact_iff_compactSpace (V.ι ≫ c)).mpr inferInstance
  let h := (etaleFundamentalGroupMulEquiv P).toMonoidHom.comp (etaleFundamentalGroupMap g y).toMonoidHom
  let σ := ρ.comp h
  have cσ : Continuous σ := cont.comp ((continuous_etaleFundamentalGroupMulEquiv P).comp (etaleFundamentalGroupMap g y).continuous)
  let p := ringChar L
  have : CharP L p := ringChar.charP L
  have : Fact p.Prime := ⟨CharP.char_is_prime L p⟩
  obtain ⟨m,_,card⟩ := FiniteField.card L p
  have away : 2 ≠ p := fun eq ↦ odd ((Algebra.ringChar_eq k L).trans eq.symm)
  let J : CompactificationOf (Over.mk c) := (hasCompactification_of_compactSpace_quasiSeparatedSpace c).choose
  have unit (t : closedPoints C) (ht : t.val ∈ Set.range (B.inclusion.map j).base) :
      ∀ z, ((σ (geometricFrobeniusFamily c y t)).val.charpoly.map ι).IsRoot z → ‖z‖ = 1 := by
    obtain ⟨z,hz⟩ := ht
    have mem : t.val ∈ V := hz ▸ z.property
    simpa only [coefficientRootRadiusAt,Real.rpow_zero,one_pow] using openRoots t mem
  have roots := curveUnitRoots_of_nonemptyOpen B c J p m card away ι j y σ cσ unit b
  simpa only [coefficientRootRadiusAt,Real.rpow_zero,one_pow] using atPoint.mp
    (by simpa only [coefficientRootRadiusAt,Real.rpow_zero,one_pow] using roots)

include d odd in
/-- For an arbitrary finite coefficient field each complex embedding
retains its own radius across the entire smooth principal stratum. -/
theorem smoothAffine_coefficientRadii_of_nonemptyOpen {E : Type} [Field E] [Algebra ℚ_[2] E]
    {l r : ℕ} (b : Module.Basis (Fin l) ℚ_[2] E) (ρ : EtaleFundamentalGroup X x →* GL (Fin r) E)
    (ct : Continuous (restrictScalarsRep b ρ)) (pos : 0 < r) (a : closedPoints X) (mark : a.val ∈ U)
    (ι : ℚ_[2] →+* ℂ) (β : (E →+* ℂ) → ℝ)
    (onOpen : ∀ θ : E →+* ℂ, (∀ c, θ (algebraMap ℚ_[2] E c) = ι c) →
      0 < β θ ∧ ∀ y : closedPoints X, y.val ∈ U → ∀ z : ℂ,
        ((ρ (Fr y)).val.charpoly.map θ).IsRoot z → ‖z‖ = (β θ)^residueDegree f y.val) :
    ∀ θ : E →+* ℂ, (∀ c, θ (algebraMap ℚ_[2] E c) = ι c) → ∀ y : closedPoints X, ∀ z : ℂ,
      ((ρ (Fr y)).val.charpoly.map θ).IsRoot z → ‖z‖ = (β θ)^residueDegree f y.val :=
  coefficientRadii_of_rationalUnitExtension f x b ρ ct pos a U mark ι β onOpen
    (fun τ cτ ↦ smoothAffine_unitRoots_of_nonemptyOpen f d odd U x ⟨a.val,mark⟩ τ cτ ι)

end DimensionGrowth
