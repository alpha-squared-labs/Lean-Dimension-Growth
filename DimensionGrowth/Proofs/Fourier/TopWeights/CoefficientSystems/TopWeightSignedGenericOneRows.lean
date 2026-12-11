/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightSignedFiniteTowerRealization
public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightGenericOneOrderRows
public import DimensionGrowth.Proofs.Fourier.TopWeights.CoefficientSystems.TopWeightSignedSourceResidualGenerators

/-! The original Artin–Schreier–Kummer tower on an irreducible family
of generic dimension at most one has realizable compact rows on one open. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits Topology AlgebraicGeometry Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier DimensionGrowth.Fourier EtaleLinearHom KummerSign ArtinSchreierTwist.FiniteCoefficients EtaleCompactSections
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 180000
attribute [local irreducible] characterOrder characterCoefficientField
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

variable {k A K : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A] [Field K] [Fintype K]
  (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (r u : A) (unit : IsUnit u) (two : IsUnit (2:A)) (et : Algebra.Etale A (Cover u))
  [IsIntegral (Spec (.of A))] [IsNormal (Spec (.of A))] [IsNoetherianRing A] (x : GeometricPoint (Spec (.of A)))
  (B : BigEtaleSite.{0}) (hA : B.Contains (Spec (.of A))) {Y : B.Scheme} [IsIntegral Y.obj] [IsNormal Y.obj] [IsAffine Y.obj]
  (g : B.obj (Spec (.of A)) hA ⟶ Y) [LocallyOfFiniteType (B.inclusion.map g)] [IsSeparated (B.inclusion.map g)]
  (J : CompactificationOf (Over.mk (B.inclusion.map g))) (f : Y.obj ⟶ Spec (.of K)) [LocallyOfFiniteType f]
local notation "O" => ↥(characterOrder ι ψ)
local notation "P" => positivePrecision ⋙ signedPrecisionDiagram ι ψ u et r
local notation "G" => signedOrderAdicSheaf (L:=k) ι ψ r u unit two x B hA
local instance : IsNoetherian (B.obj _ hA).obj := inferInstanceAs (IsNoetherian (Spec (.of A)))

include unit two x in
/-- All compact rows of the actual signed order tower are finite lisse and
realizable after one common affine shrink of a family of generic dimension at most one. -/
theorem signedGenericOneOrderRows (odd : ringChar k ≠ 2)
    (bound : topologicalKrullDim ((B.inclusion.map g).fiber (genericPoint Y.obj)) ≤ 1) :
    ∃ W : Y.obj.Opens, IsAffineOpen W ∧ (W : Set Y.obj).Nonempty ∧ ∀ [IrreducibleSpace W.toScheme] (y : GeometricPoint W.toScheme) (i : ℤ),
      finiteRealizableOnOpen ι ψ f ((P) ⋙ lowerShriekHomology (O) (B.inclusion.map g) J i) W y := by
  have levels := signedPrecision_lisseExponent ι ψ r u unit two et
  let p := ringChar K
  have : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  obtain ⟨n,_,card⟩ := FiniteField.card K p
  have away : 2 ≠ p := by
    let φ : K →+* A := (Spec.preimage (B.inclusion.map g ≫ f)).hom
    let := φ.toAlgebra
    exact fun eq ↦ odd ((Algebra.ringChar_eq k A).trans ((Algebra.ringChar_eq K A).symm.trans eq.symm))
  obtain ⟨wt,re⟩ := signedOrderAdic_weightZeroRealizable (L:=k) ι ψ r u unit two x B hA (B.inclusion.map g ≫ f)
    (p^(n:ℕ)) (ι.comp (algebraMap ℚ_[2] Coeff))
  have : IrreducibleSpace (B.obj _ hA).obj := inferInstanceAs (IrreducibleSpace (Spec (.of A)))
  have residual := signedSource_residualPrecisionFamily ι ψ r u unit two et odd
  exact genericOne_compactOrderRows ι ψ p n card away B g J f (P)
    (fun t ↦ ⟨t.unop+1,(levels t).2⟩) 1 (by simpa only [pow_one] using residual)
    (G) (signedOrderAdic_isLisse (L:=k) ι ψ r u unit two x B hA) re 0 wt (𝟭 _)
    (DyadicallyIsogenous.of_iso (RatioLeray.signedPrecision_adicTowerIso ι ψ r u unit two et x B hA odd).symm) bound

end DimensionGrowth.Deligne
