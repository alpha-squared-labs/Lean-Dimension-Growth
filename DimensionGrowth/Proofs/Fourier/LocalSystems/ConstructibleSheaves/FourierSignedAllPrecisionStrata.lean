/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierSignedAllPrecisionOpen
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.IteratedRefinement
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.GlobalStratification
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.BoundednessTorsion
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.ConstructibleKernelCokernel

/-! One global finite locally closed stratification of a fixed chart works
for every cohomological degree of every signed dyadic precision. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Fourier
open BettiPhaseGraph EllipticArtinSchreier KummerSign ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
  etaleModuleInverseImage_preservesFiniteColimits
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k A : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A] [Algebra k A]
  (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (u : A) (et : Algebra.Etale A (Cover u)) (r : A)
  (B : BigEtaleSite.{0}) (Y : B.Scheme) [CompactSpace Y.obj] [QuasiSeparatedSpace Y.obj]
  (π : Spec (.of A) ⟶ Y.obj) [IsSeparated π] [LocallyOfFinitePresentation π] [QuasiCompact π]
  (j : CompactificationOf (Over.mk π))
local notation "R" n:arg => characterOrderLevel ι ψ ((n:ℕ)+1)
local notation "qₙ" n:arg => (orderLevelMap ι ψ ((n:ℕ)+1)).comp (modPow k (n+1))
local notation "G" n:arg => finiteEtaleSignedCoefficient (qₙ n) u et r (originalOrderCharacter ι ψ n)
local notation "H" n:arg i:arg => signedOrderCompactCohomology u et r B Y π j ι ψ n i

/-- One finite algebraic stratification of the entire qcqs parameter target
works simultaneously for all ordinary degrees and positive precisions of
the compact direct image. The strata depend on this chart and character. -/
theorem signedOrder_allPrecisionsStratification (hA : B.Contains (Spec (.of A)))
    (unit : IsUnit u) (odd : ringChar k ≠ 2) :
    ∃ s : ConstructibleStratification B Y ⊤,∀ a n i,IsFiniteTypeLocallyConstant (R n)
      (s.piece a).obj.smallEtaleTopology
      ((etaleModuleInverseImage.{0,0} (R n) (B.inclusion.map (s.inclusion a))).obj (H n i)) := by
  have two : IsUnit (2:A) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (Ring.two_ne_zero odd)).map (algebraMap k A)
  let K := (DerivedCategory.Plus.singleFunctor _ 0).obj (G 0)
  let D := derivedLowerShriek.{0,0} π j (R 0)
  have : (D.obj K).IsGE 0 := isGE_derivedLowerShriek_obj (R 0) π j K 0
  obtain ⟨N,bound⟩ := exists_isLE_derivedLowerShriek_of_isTorsionPlus (R 0) π j
  have : (D.obj K).IsLE (0+(N:ℤ)) := (DerivedCategory.Plus.isLE_ι_obj_iff ..).mp
    (bound K (fun d ↦ isTorsionEtaleModule_of_finite (R 0) _ _) 0 inferInstance)
  let Local (s : ConstructibleStratification B Y ⊤) (a : Fin s.n) (i : ℤ) :=
    IsFiniteTypeLocallyConstant (R 0) (s.piece a).obj.smallEtaleTopology
      ((etaleModuleInverseImage.{0,0} (R 0) (B.inclusion.map (s.inclusion a))).obj (H 0 i))
  have each (d : Fin (N+1)) : ∃ s : ConstructibleStratification B Y ⊤,∀ a,Local s a (d.val:ℤ) := by
    have hc := signedCompact_constructible (qₙ 0) u et r (originalOrderCharacter ι ψ 0)
      B hA Y π j unit two (d.val:ℤ)
    obtain ⟨s,h⟩ := (isConstructibleModuleSheaf_iff_exists_stratification B Y (R 0) _).mp hc
    refine ⟨s,fun a ↦ ?_⟩
    apply (SmallEtale.isFiniteTypeLocallyConstant_sheafEquiv_inverse_iff B (s.piece a) (R 0) _).mp
    exact isFiniteTypeLocallyConstant_congr _ (R 0)
      (etaleModulesToSmallEtalePullbackIso B (R 0) (s.inclusion a) _).symm (h a)
  choose t lt using each
  obtain ⟨s,refines⟩ := ConstructibleStratification.exists_refines_forall t
  refine ⟨s,fun a ↦ signedOrder_allPrecisions_afterInverseImage ι ψ u et r B Y π j unit odd
    (B.inclusion.map (s.inclusion a)) (fun i ↦ ?_)⟩
  by_cases inside : (0 : ℤ) ≤ i ∧ i ≤ (N : ℤ)
  · let d : Fin (N+1) := ⟨i.toNat,by omega⟩
    obtain ⟨b,g,_,fac⟩ := refines d a
    have fit : (d.val:ℤ)=i := by dsimp [d]; omega
    have atB := lt d b
    change IsFiniteTypeLocallyConstant (R 0) _ ((etaleModuleInverseImage (R 0)
      (B.inclusion.map ((t d).inclusion b))).obj (H 0 (d.val:ℤ))) at atB
    rw [fit] at atB
    rw [←fac,Functor.map_comp]
    exact isFiniteTypeLocallyConstant_congr _ (R 0)
      (etaleModuleInverseImageCompObjIso (R 0) (B.inclusion.map g) _ _).symm
      (isLocallyConstantWith_inverseImage (R 0) (ModuleCat.isFG (R 0)) (B.inclusion.map g) atB)
  · have z : IsZero (H 0 i) := by
      by_cases neg : i < 0
      · exact DerivedCategory.Plus.isZero_homology_of_isGE (D.obj K) 0 i neg
      · exact DerivedCategory.Plus.isZero_homology_of_isLE (D.obj K) (0+(N:ℤ)) i (by omega)
    exact isFiniteTypeLocallyConstant_congr _ (R 0)
      ((etaleModuleInverseImage (R 0) (B.inclusion.map (s.inclusion a))).map_isZero z).isoZero.symm
      (isFiniteTypeLocallyConstant_zero _ (R 0))

end DimensionGrowth.Fourier
