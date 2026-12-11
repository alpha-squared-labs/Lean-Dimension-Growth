/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericSmoothPair
public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierAlgebraicSpecializationRanks
import all DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierAlgebraicSpecializationRanks
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.LisseExtVanishing
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Cohomology.FermatProjectionLisse

/-! Compact integration of a separated phase on any affine product. The
fibre scheme and its phase may be arbitrary and need no smooth compactification.
The first dyadic layer splits into two Artin–Schreier lines, including a
phase depending on the parameters. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.ConstantSheaf
open Stacks.ArtinSchreier MonoidalCategory
namespace DimensionGrowth.Fourier
open PhasePair WeilDeformation BettiPhaseGraph EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] HasDerivedCategory.standard hasSheafify_etaleModules_fourierKernel
  Sheaf.monoidalCategory isMonoidal_W_etaleModules
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Arithmetic
variable {K Λ : Type} [Field K] [CommRing Λ] [Finite Λ]
/-- The compact cohomology sheaves of any constructible coefficient on
a separated finite-type scheme over a field are lisse on that field. -/
theorem compactLisseOverField {X : Scheme.{0}} (f : X ⟶ Spec (.of K)) [IsSeparated f]
    [LocallyOfFinitePresentation f] [QuasiCompact f] (j : CompactificationOf (Over.mk f))
    (G : EtaleModules.{0,0} Λ X) (loc : IsConstructibleEtaleModule Λ G) (i : ℤ) :
    IsFiniteTypeLocallyConstant Λ (Spec (.of K)).smallEtaleTopology (relativeCompactCohomology Λ f j G i) := by
  let B := BigEtaleSite.ofSet ({X,Spec (.of K)} : Set Scheme.{0})
  have hX : B.Contains X := BigEtaleSite.contains_ofSet _ (by simp)
  have hY : B.Contains (Spec (.of K)) := BigEtaleSite.contains_ofSet _ (by simp)
  have : CompactSpace (B.obj _ hY).obj := inferInstanceAs (CompactSpace (Spec (.of K)))
  have : QuasiSeparatedSpace (B.obj _ hY).obj := inferInstanceAs (QuasiSeparatedSpace (Spec (.of K)))
  have input := (isConstructibleEtaleModule_iff_isConstructibleModuleSheaf Λ B hX G).1 loc
  have out := (isConstructibleEtaleModule_homology_derivedLowerShriek_of_isConstructible B
    (X:=B.obj _ hX) (Y:=B.obj _ hY) f j Λ).1 ((DerivedCategory.Plus.singleFunctor _ 0).obj G)
    (fun q ↦ ⟨isConstructibleEtaleModule_homology_singleFunctor input q,isTorsionEtaleModule_of_finite Λ _ _⟩) i
  exact isFiniteTypeLocallyConstant_of_isConstructibleEtaleModule_specField Λ K
    ((isConstructibleEtaleModule_iff_isConstructibleModuleSheaf Λ B hY _).2 out)

/-- On the product with any parameter scheme, compact integration of the
external product of a constructible fibre sheaf and a locally free base
sheaf is lisse in every degree. -/
theorem compactLisseExteriorOverField {X T V : Scheme.{0}} (f : X ⟶ Spec (.of K))
    [IsSeparated f] [LocallyOfFinitePresentation f] [QuasiCompact f]
    (j : CompactificationOf (Over.mk f)) {s : T ⟶ Spec (.of K)} {a : V ⟶ X} {p : V ⟶ T}
    (sq : IsPullback a p f s) (G : EtaleModules.{0,0} Λ X) (cg : IsConstructibleEtaleModule Λ G)
    (M : EtaleModules.{0,0} Λ T) (lm : IsLocallyFreeEtaleModule Λ M) (i : ℤ) :
    IsFiniteTypeLocallyConstant Λ T.smallEtaleTopology
      (relativeCompactCohomology Λ p (j.baseChange sq)
        ((etaleModuleInverseImage.{0,0} Λ a).obj G ⊗ (etaleModuleInverseImage.{0,0} Λ p).obj M) i) := by
  have hG := isLocallyConstantWith_inverseImage Λ (ModuleCat.isFG Λ) s
    (compactLisseOverField f j G cg i)
  apply isFiniteTypeLocallyConstant_congr _ Λ (relativeCompactExteriorIso Λ j sq G M lm i).symm
  intro U
  obtain ⟨I,V,a,cov,ht⟩ := isLocallyConstantWith_tensor Λ (fun E ↦ ModuleCat.isFG Λ E)
    (fun E ↦ Module.Free Λ E ∧ Module.Finite Λ E) hG lm U
  refine ⟨I,V,a,cov,fun t ↦ ?_⟩
  obtain ⟨_,⟨E,F,hE,hF,rfl⟩,e⟩ := ht t
  refine ⟨E ⊗ F,(ModuleCat.isFG_iff _).2 ?_,e⟩
  have := (ModuleCat.isFG_iff E).1 hE
  have := hF.2
  exact inferInstanceAs (Module.Finite Λ (TensorProduct Λ E F))
end Arithmetic

section Product
variable {k K A R V : Type} [Field k] [Fintype k] [Field K]
  [CommRing A] [Algebra k A] [ConnectedSpace (Spec (.of A))]
  [CommRing R] [Algebra k R] [ConnectedSpace (Spec (.of R))]
  [CommRing V] [Nontrivial V] [Algebra k V] [IsIntegral (Spec (.of V))] [IsNormal (Spec (.of V))]
  (f : Spec (.of A) ⟶ Spec (.of K)) [IsSeparated f] [LocallyOfFinitePresentation f] [QuasiCompact f]
  (s : Spec (.of R) ⟶ Spec (.of K)) (a : A →ₐ[k] V) (p : R →ₐ[k] V)
  (sq : IsPullback (coordinateSpec k a) (coordinateSpec k p) f s)
  (j : CompactificationOf (Over.mk f)) (B : BigEtaleSite.{0})
  (hA : B.Contains (Spec (.of A))) (hR : B.Contains (Spec (.of R))) (hV : B.Contains (Spec (.of V)))
  (P : A) (Q : R) (w : V) (unit : IsUnit w) (et : Algebra.Etale V (KummerSign.Cover w))
  (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "Y" => B.obj (Spec (.of R)) hR
local notation "π" => coordinateSpec k p
local notation "phase" => a P + p Q
local notation "O" => ↥(characterOrder ι ψ)
local notation "L" n:arg => characterOrderLevel ι ψ ((n:ℕ)+1)
local notation "q₁" => (orderLevelMap ι ψ 1).comp (modPow k 1)

include odd unit hA hV j sq in
/-- Every separated phase P(x)+Q(z), with any regular Kummer unit on the
normal integral affine product, has lisse original signed compact cohomology
at every positive dyadic precision and in every degree. -/
theorem signedOrder_separatedFamily (J : CompactificationOf (Over.mk (π)))
    {T : Scheme.{0}} (g : T ⟶ (Y).obj) :
    ∀ n : ℕ, ∀ i : ℤ, IsFiniteTypeLocallyConstant (L n) T.smallEtaleTopology
      ((etaleModuleInverseImage.{0,0} (L n) g).obj
        (signedOrderCompactCohomology w et (phase) B (Y) (π) J ι ψ n i)) := by
  have two : IsUnit (2:V) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (Ring.two_ne_zero odd)).map (algebraMap k V)
  have zero : (2 : L 0) = 0 := by
    change Ideal.Quotient.mk ((Ideal.span ({(2:O)} : Set (O)))^1) (2:O) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem,pow_one]
    exact Ideal.subset_span (Set.mem_singleton _)
  let χ := originalOrderCharacter ι ψ 0
  let x := GeometricPoint.ofPoint (Spec (.of A)) (Classical.choice ‹ConnectedSpace (Spec (.of A))›.toNonempty)
  let y := GeometricPoint.ofPoint (Spec (.of R)) (Classical.choice ‹ConnectedSpace (Spec (.of R))›.toNonempty)
  let z := GeometricPoint.ofPoint (Spec (.of V)) (genericPoint (Spec (.of V)))
  let F := phaseLevelSheaf (L 0) χ B hA x P
  let M := phaseLevelSheaf (L 0) χ B hR y Q
  have lf := isLocallyFreeEtaleModule_artinSchreierLevelSheaf k A P (L 0) χ B hA x
    (ArtinSchreierTwist.SchemeMonodromy.fibreLift (k:=k) P x)
  have lm := isLocallyFreeEtaleModule_artinSchreierLevelSheaf k R Q (L 0) χ B hR y
    (ArtinSchreierTwist.SchemeMonodromy.fibreLift (k:=k) Q y)
  obtain ⟨ea⟩ := phaseLevelSheaf_pullback (L 0) χ B hV z hA x a P
  obtain ⟨eb⟩ := phaseLevelSheaf_pullback (L 0) χ B hV z hR y p Q
  obtain ⟨ec⟩ := signedCoefficient_modTwo_additiveIso (q₁) w unit two et zero (phase) χ B hV z
  let e := (ea ⊗ᵢ eb) ≪≫ artinSchreierLevelSheafTensorIso k V _ _ (L 0) χ B hV z _ _
    (ArtinSchreierTwist.SchemeMonodromy.fibreLift (k:=k) (phase) z) ≪≫ ec.symm
  let H i := DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} (L 0) (Spec (.of R))) i
  let E := DerivedCategory.Plus.singleFunctor (EtaleModules.{0,0} (L 0) (Spec (.of V))) 0
  let J₀ := j.baseChange sq
  let W := E.obj (finiteEtaleSignedCoefficient (q₁) w et (phase) χ)
  have : LocallyOfFiniteType (π) := MorphismProperty.of_isPullback (P:=@LocallyOfFiniteType) sq inferInstance
  have : IsSeparated (π) := MorphismProperty.of_isPullback (P:=@IsSeparated) sq inferInstance
  have : QuasiCompact (π) := MorphismProperty.of_isPullback (P:=@QuasiCompact) sq inferInstance
  let change := (derivedLowerShriekCompactificationIsoUniv (π) J₀ J (L 0)).app
    ⟨W,isTorsionPlus_of_finite (L 0) (Spec (.of V)) W⟩
  apply signedOrder_allPrecisions_afterInverseImage ι ψ w et (phase) B (Y) (π) J unit odd g
  intro i
  exact isFiniteTypeLocallyConstant_etaleModuleInverseImage_of_hom g _ _
    (isFiniteTypeLocallyConstant_congr _ _ ((H i).mapIso
      ((derivedLowerShriek.{0,0} (π) J₀ (L 0)).mapIso (E.mapIso e) ≪≫ change))
      (compactLisseExteriorOverField f j sq F (isConstructibleEtaleModule_of_isLocallyFreeEtaleModule _ lf) M lm i))

include odd unit hA hV j sq in
/-- All geometric rational ranks agree on each connected parameter pullback,
including the torsion in the original cohomology tower before rationalization. -/
theorem separatedFamily_geometricRanks (J : CompactificationOf (Over.mk (π)))
    (Z : B.Scheme) [ConnectedSpace Z.obj] (g : Z.obj ⟶ (Y).obj) (x y : GeometricPoint Z.obj) (i : ℤ) :
    geometricSignedFibreRank ι w et (phase) B (Y) (π) J ψ (x.map g) i =
      geometricSignedFibreRank ι w et (phase) B (Y) (π) J ψ (y.map g) i := by
  have loc := signedOrder_separatedFamily f s a p sq j B hA hR hV P Q w unit et odd ι ψ J g
  exact signedStratum_fibreOrderRank_eq ι ψ w et (phase) B (Y) (π) J Z g i (fun n ↦ loc n i) x y
end Product

section Polynomial
open Polynomial
variable {k : Type} [Field k] [Fintype k] (m : ℕ)
local notation "A" n:arg => MvPolynomial (Fin n) k
local notation "π" => coordinateSpec k (tailCoordinates k m)
local notation "phase" P:arg Q:arg => firstCoordinate k m P + tailCoordinates k m Q

/-- In particular the whole affine parameter space works for any polynomial
P in one fibre coordinate, of any degree, plus any parameter polynomial Q.
There is no compactification or boundary-smoothness input for this family. -/
theorem signedOrder_polynomialSeparated (P : k[X]) (Q : A m) (w : A (m+1))
    (unit : IsUnit w) (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (B : BigEtaleSite.{0}) (J : CompactificationOf (Over.mk (π)))
    {T : Scheme.{0}} (g : T ⟶ Spec (.of (A m))) :
    let two : IsUnit (2 : A (m+1)) := by
      simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (Ring.two_ne_zero odd)).map (algebraMap k (A (m+1)))
    ∀ n : ℕ, ∀ i : ℤ, IsFiniteTypeLocallyConstant (characterOrderLevel ι ψ (n+1)) T.smallEtaleTopology
      ((etaleModuleInverseImage.{0,0} _ g).obj (signedOrderCompactCohomology w
        (KummerSign.cover_finiteEtale w unit two).1 (phase P Q) B
        (B.obj _ (schemeSizeBelow_spec_mvPolynomial k B (Fin m))) (π) J ι ψ n i)) := by
  have : LocallyOfFiniteType (affineLineStructureMap k) := locallyOfFiniteType_specPolynomial k
  have : LocallyOfFinitePresentation (affineLineStructureMap k) := LocallyOfFinitePresentation.iff_locallyOfFiniteType.2 ‹_›
  let j : CompactificationOf (Over.mk (affineLineStructureMap k)) := IsCofiltered.nonempty.some
  let : ConnectedSpace (Spec (.of k[X])) := inferInstanceAs (ConnectedSpace (PrimeSpectrum k[X]))
  let : ConnectedSpace (Spec (.of (A m))) := inferInstanceAs (ConnectedSpace (PrimeSpectrum (A m)))
  have : IsNormal (Spec (.of (A (m+1)))) := isNormal_spec_of_isIntegrallyClosed (A (m+1))
  exact signedOrder_separatedFamily (affineLineStructureMap k) _ (firstCoordinate k m) (tailCoordinates k m)
    (affineCoordinateSquare k m) j B (schemeSizeBelow_spec_polynomial k B)
    (schemeSizeBelow_spec_mvPolynomial k B (Fin m)) (schemeSizeBelow_spec_mvPolynomial k B (Fin (m+1)))
    P Q w unit _ odd ι ψ J g

end Polynomial
end DimensionGrowth.Fourier
