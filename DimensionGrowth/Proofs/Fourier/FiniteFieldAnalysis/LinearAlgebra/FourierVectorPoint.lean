/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierVectorFrequency
import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.Convolution.FourierConvolutionFibre
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierPointTransform
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ProjectionFormulaProp

/-! The normalized vector transform of a rational skyscraper and its linear phase. -/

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
set_option maxHeartbeats 600000
variable (k : Type) [Field k] (m : ℕ)
local notation "R₀" => MvPolynomial (Fin m) k
local notation "V" => Spec (.of (R₀))
local notation "π" => fourierVectorBase k m
local notation "p₁" => pullback.fst (π) (π)
local notation "p₂" => pullback.snd (π) (π)

/-- The source point of the skyscraper with coordinates c. -/
abbrev vectorRationalPoint (c : Fin m → k) : Spec (.of k) ⟶ (V) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom (algebraMap k k) c))

instance (c : Fin m → k) : IsClosedImmersion (vectorRationalPoint k m c) :=
  IsClosedImmersion.spec_of_surjective _ fun a ↦ ⟨MvPolynomial.C a, by simp⟩

private theorem rational_over (c : Fin m → k) : vectorRationalPoint k m c ≫ (π) = 𝟙 _ := by
  simpa [vectorRationalPoint,Spec.algebraMap] using vectorPoint_over k m c

/-- On the fibre over c the frequency runs freely. -/
@[expose] def vectorPointSection (c : Fin m → k) : (V) ⟶ pullback (π) (π) :=
  pullback.lift ((π) ≫ vectorRationalPoint k m c) (𝟙 _) (by simp [rational_over])

private theorem section_square (c : Fin m → k) :
    IsPullback (vectorPointSection k m c) (π) (p₁) (vectorRationalPoint k m c) := by
  refine IsPullback.of_right (h₁₂ := (p₂)) (h₂₂ := (π)) (v₁₃ := (π)) ?_
    (pullback.lift_fst ..) (IsPullback.of_hasPullback (π) (π)).flip
  rw [show vectorPointSection k m c ≫ (p₂) = 𝟙 _ from pullback.lift_snd .., rational_over]
  exact IsPullback.of_horiz_isIso ⟨by simp⟩

/-- At a test frequency v, the phase of the point kernel is the linear form c·v. -/
theorem vectorPointSection_coordinate (c : Fin m → k) {Y : Scheme.{0}} (v : Y ⟶ (V)) :
    affineLineCoordinate k ((v ≫ vectorPointSection k m c) ≫ fourierVectorPairing k m) =
      ∑ i : Fin m, specHomRingHom (v ≫ (π)) (c i) * specHomRingHom v (MvPolynomial.X i) := by
  rw [fourierVectorPairing_coordinate]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Category.assoc,vectorPointSection,pullback.lift_fst,pullback.lift_snd,Category.comp_id]
  rw [← Category.assoc, vectorRationalPoint,specHomRingHom_comp_specMap]
  simp

variable [Fintype k] (Λ : Type) [CommRing Λ] [Finite Λ] (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
    (j : CompactificationOf (Over.mk (fourierVectorBase k m)))
local notation "Sh" X => EtaleModules.{0,0} Λ X
local notation "I" f => etaleModuleInverseImage.{0,0} Λ f
local notation "D" f => etaleModuleDerivedInverseImagePlus.{0,0} Λ f
local notation "S" q => DerivedCategory.Plus.singleFunctor _ q
local notation "L" => fourierVectorKernel k m Λ ψ B o
local instance (X : Scheme.{0}) : HasSheafify X.smallEtaleTopology (ModuleCat.{1} Λ) := hasSheafifyEtale X Λ

/-- On the rational skyscraper of any arithmetic coefficient sheaf N, the
normalized transform is the linear Artin–Schreier twist of its pullback,
concentrated in degree −m. -/
theorem normalizedVector_rationalPoint (c : Fin m → k) (N : Sh (Spec (.of k))) :
    Nonempty ((normalizedVectorTransform k m Λ ψ B o j).obj ((S 0).obj
      ((etaleModuleDirectImage.{0,0} Λ (vectorRationalPoint k m c)).obj N)) ≅
      (S (-(m:ℤ))).obj ((I (π)).obj N ⊗ (I (vectorPointSection k m c)).obj (L))) := by
  let ic := vectorRationalPoint k m c
  let sc := vectorPointSection k m c
  let pb := IsPullback.of_hasPullback (π) (π)
  let sq := (section_square k m c).flip
  have : CompactSpace ↥(pullback (π) (π)) := QuasiCompact.compactSpace_of_compactSpace (p₂)
  have : QuasiSeparatedSpace ↥(pullback (π) (π)) := quasiSeparatedSpace_of_quasiSeparated (p₂)
  have : LocallyOfFiniteType (p₂) := MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) pb inferInstance
  have : IsSeparated (p₂) := MorphismProperty.of_isPullback (P := @IsSeparated) pb inferInstance
  have : IsClosedImmersion sc := MorphismProperty.of_isPullback (P := @IsClosedImmersion) sq inferInstance
  have sec : sc ≫ (p₂) = 𝟙 _ := pullback.lift_snd ..
  have : IsProper (sc ≫ (p₂)) := by rw [sec]; infer_instance
  have : IsIntegralHom (sc ≫ (p₂)) := by rw [sec]; infer_instance
  have free : IsLocallyFreeEtaleModule Λ (L) := isLocallyFreeEtaleModule_inverseImage Λ (fourierVectorPairing k m)
    (isLocallyFreeEtaleModule_affineLineArtinSchreierSheaf k Λ ψ B o)
  have ht := fourierVectorKernel_exact k m Λ ψ B o
  have hs : IsExactTensorRight Λ ((I sc).obj (L)) := isExactTensorRight_of_isLocallyFreeEtaleModule (isLocallyFreeEtaleModule_inverseImage Λ sc free)
  let jc := CompactificationOf.ofProper ic
  let jsc := jc.baseChange sq
  let jP := j.baseChange pb
  let jid := CompactificationOf.ofProper (sc ≫ (p₂))
  let N₀ := (DerivedCategory.Plus.singleFunctor (Sh (Spec (.of k))) 0).obj N
  let T := etaleModuleDerivedTensorRight Λ (L) ht
  let U := etaleModuleDerivedTensorRight Λ _ hs
  let A := (I (π)).obj N ⊗ (I sc).obj (L)
  let e := (Stacks.DerivedFunctor.exactSingleFunctorRightDerivedPlusIso
      (etaleModuleDirectImage.{0,0} Λ ic) 0).app N ≪≫ ((derivedLowerShriekOfProperIso Λ ic).app N₀).symm
  let base := (isoOfIsTorsionPlusι (derivedLowerShriekBaseChangeIso Λ sq jc)).app N₀
  let proj := (isoOfIsTorsionPlusι ((derivedLowerShriekProjectionFormula Λ) sc jsc (L) free ht hs).some).app
    ((D (π)).obj N₀)
  let comp := (isoOfIsTorsionPlusι (derivedLowerShriekCompIso Λ sc (p₂) jsc jP jid)).app (U.obj ((D (π)).obj N₀))
  have := hs.1
  have := hs.2.1
  have := hs.2.2
  let tensor : U.obj ((D (π)).obj N₀) ≅ (S 0).obj A :=
    U.mapIso ((Stacks.DerivedFunctor.exactMapDerivedCategoryPlusSingle (I (π)) 0).app N) ≪≫
      (Stacks.DerivedFunctor.exactMapDerivedCategoryPlusSingle (tensorRight ((I sc).obj (L))) 0).app _
  let idPush := (derivedLowerShriekOfProperIso Λ (sc ≫ (p₂))).app ((S 0).obj A) ≪≫
    ((Stacks.DerivedFunctor.exactSingleFunctorRightDerivedPlusIso
      (etaleModuleDirectImage.{0,0} Λ (sc ≫ (p₂))) 0).app A).symm ≪≫
    (S 0).mapIso (eqToIso (by rw [sec]) ≪≫ (etaleModuleDirectImageIdIso Λ _).app A)
  let integral := (derivedLowerShriek.{0,0} (p₂) jP Λ).mapIso
      (T.mapIso ((D (p₁)).mapIso e ≪≫ base) ≪≫ proj.symm) ≪≫ comp.symm ≪≫
    (derivedLowerShriek.{0,0} (sc ≫ (p₂)) jid Λ).mapIso tensor ≪≫ idPush
  exact ⟨(shiftFunctor _ (m:ℤ)).mapIso integral ≪≫
    ((DerivedCategory.Plus.singleFunctors (Sh (V))).shiftIso (m:ℤ) (-(m:ℤ)) 0 (by omega)).app A⟩

end DimensionGrowth.Fourier
