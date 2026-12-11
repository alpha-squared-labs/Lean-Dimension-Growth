/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOrientationProjection
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierVectorInversion

/-! The normalized square on bounded constructible complexes with finite
coefficients, retaining the arithmetic orientation and the negation map. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  Stacks.ArtinSchreier Stacks.Blowup Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
local instance (Λ : Type) [CommRing Λ] (X : Scheme.{0}) :
    HasSheafify X.smallEtaleTopology (ModuleCat.{1} Λ) := hasSheafifyEtale X Λ
variable (k : Type) [Field k] [Fintype k] (m : ℕ) {Λ : Type} [CommRing Λ] [Finite Λ]
variable (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "π" => fourierVectorBase k m
local notation "P" => MvPolynomial (Fin m) k
local notation "V" => Spec (.of (P))
local notation "r" => Spec.map (CommRingCat.ofHom (MvPolynomial.C : (P) →+* MvPolynomial (Fin m) (P)))
local notation "Sh" => EtaleModules.{0,0} Λ (V)
local notation "p₂" => pullback.snd (π) (π)

/-- For each bounded constructible complex, taking the normalized transform
twice gives its arithmetic orientation twist pushed forward by vector negation. -/
theorem normalizedVectorSquare_orientation
    (j : CompactificationOf (Over.mk (π))) (jl : CompactificationOf (Over.mk (affineLineStructureMap k)))
    (sum : ∑ b : k, ψ b = 0) (unit : IsUnit (Fintype.card k : Λ))
    (M : DerivedCategory.Plus (Sh)) (a : ℤ) (h : ℕ) (lo : M.IsGE a) (hi : M.IsLE (a+h))
    (co : ∀ i, a ≤ i → i ≤ a+h → IsConstructibleEtaleModule Λ ((DerivedCategory.Plus.homologyFunctor _ i).obj M)) :
    let F := normalizedVectorTransform k m Λ ψ B o j
    let L := orientationTwist k Λ (P) jl m (𝟙_ (Sh))
    let ex := isExactTensorRight_of_isLocallyFreeEtaleModule (orientationTwist_locallyFree k Λ (P) jl unit m _ (isLocallyFreeEtaleModule_tensorUnit Λ (V)))
    Nonempty (F.obj (F.obj M) ≅ (etaleModuleDerivedDirectImage.{0,0} Λ (vectorNegation k m)).obj
      ((etaleModuleDerivedTensorRight Λ L ex).obj M)) := by
  let g := vectorAntidiagonal k m ≫ (p₂)
  let jp := j.baseChange (IsPullback.of_hasPullback (π) (π))
  let jo := j.baseChange (vectorOuter_isPullback k m)
  have : LocallyOfFiniteType (r) := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : QuasiCompact (r) := quasiCompact_of_compactSpace (r)
  let jr : CompactificationOf (Over.mk (r)) := IsCofiltered.nonempty.some
  let d : ℤ := 2*(m:ℤ)
  let G := derivedLowerShriek.{0,0} g (jp.restrictClosed (vectorAntidiagonal k m)) Λ
  let graph := (normalizedVectorSquare_graph k m ψ B o j jo jp jr sum unit M a h lo hi co).some
  let e := vectorSpace_compactPullbackOrientation k Λ (P) jl unit m jr M
  let c := isoOfIsTorsionPlusι (derivedLowerShriekCompactificationIso g (jp.restrictClosed (vectorAntidiagonal k m)) (CompactificationOf.ofProper g) Λ)
  exact ⟨graph ≪≫ (shiftFunctor _ d).mapIso (G.mapIso e ≪≫ (G.commShiftIso (-d)).app _) ≪≫
    shiftNegShift _ d ≪≫ c.app _ ≪≫ (derivedLowerShriekOfProperIso Λ g).app _ ≪≫
    eqToIso (by dsimp [g]; rw [vectorAntidiagonal_second])⟩

end DimensionGrowth.Fourier
