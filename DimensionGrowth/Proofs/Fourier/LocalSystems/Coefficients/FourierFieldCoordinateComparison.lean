/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierFieldPairingComparison
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricFourierNaturality
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierFieldKernelConvolution
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.IntegralTransform
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ExtensionByZeroValues
import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierCoordinateBaseChange

/-! Natural comparison of geometric Fourier with the integral on the actual
coordinate product over an extension field, for any chosen compactification. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
variable (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] (m : ℕ)
    (Λ : Type) [CommRing Λ] [Finite Λ] [Fintype k] (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "π" K:arg => fourierVectorBase K m
local notation "g" => Spec.algebraMap k Ω
local notation "r" => pullback.snd (π k) (g)
local notation "q₁" => pullback.fst (π Ω) (π Ω)
local notation "q₂" => pullback.snd (π Ω) (π Ω)
local notation "sq" => fourierFieldBaseMap_isPullback k Ω m
local notation "e" => (sq).isoPullback
local notation "w" => fourierFieldProductCoordinates k Ω m
local notation "t" => fourierProductBaseChangeMap (π k) (g)
local notation "L" => fourierVectorKernel k m Λ ψ B o
local notation "H" => fieldVectorPairingKernel k Ω m Λ ψ B o
local notation "I" f:arg => etaleModuleInverseImage.{0,0} Λ f
local notation "D" f:arg => etaleModuleDerivedInverseImagePlus.{0,0} Λ f

/-- The pulled-back arithmetic character sheaf on the coordinate product
is the character sheaf of the Ω-bilinear pairing. -/
def fourierFieldProductKernelIso : (I (w)).obj ((I (t)).obj (L)) ≅ (H) :=
  ((etaleModuleInverseImageCompIso Λ (w) (t)).app (L)).symm ≪≫
    ((etaleModuleInverseImageCompIso Λ ((w) ≫ (t)) (fourierVectorPairing k m)).app _).symm ≪≫
    eqToIso (congrArg (fun f => (I f).obj (affineLineArtinSchreierSheaf k Λ ψ B o))
      (fourierFieldProductCoordinates_pairing k Ω m))

/-- After changing the coordinates, the two normalized integrals agree on all
complexes. The frequency compactification over Ω can be chosen independently. -/
def fieldVectorFourier_coordinateIso (j : CompactificationOf (Over.mk (π k)))
    (jΩ : CompactificationOf (Over.mk (π Ω))) :
    fieldVectorFourierTransform k Ω m Λ ψ B o j ≅ fieldCoordinateFourier k Ω m Λ ψ B o jΩ := by
  let J := (j.baseChange (IsPullback.of_hasPullback (π k) (π k))).baseChange (fourierProductBaseChange_isPullback (π k) (g))
  let sq' := fourierFieldProductCoordinates_isPullback k Ω m
  let ex := fourierGeometricKernel_exact k m Λ ψ B o (g)
  have flat : IsExactTensorRight Λ ((I (w)).obj ((I (t)).obj (L))) :=
    isExactTensorRight_of_isLocallyFreeEtaleModule (isLocallyFreeEtaleModule_inverseImage Λ (w)
      (isLocallyFreeEtaleModule_inverseImage Λ (t) (isLocallyFreeEtaleModule_inverseImage Λ (fourierVectorPairing k m)
        (isLocallyFreeEtaleModule_affineLineArtinSchreierSheaf k Λ ψ B o))))
  let ph := etaleModuleDerivedTensorRightIsoOfIso Λ (fourierFieldProductKernelIso k Ω m Λ ψ B o)
    flat (fieldVectorPairingKernel_exact k Ω m Λ ψ B o)
  let tensor := etaleModuleDerivedInverseImageTensorRightIso Λ (w) ((I (t)).obj (L)) ex flat ≪≫
    Functor.isoWhiskerLeft (D (w)) ph
  let proj := fourierInverseImageSquare Λ (w) (pullback.fst (r) (r)) (q₁) (e).hom (pullback.lift_fst ..)
  let ind := isoOfIsTorsionPlusι (derivedLowerShriekCompactificationIso (q₂) (J.baseChange sq')
    (jΩ.baseChange (IsPullback.of_hasPullback (π Ω) (π Ω))) Λ)
  let shriek := isoOfIsTorsionPlusι (derivedLowerShriekBaseChangeIso Λ sq' J) ≪≫ Functor.isoWhiskerLeft (D (w)) ind
  let integral := pasteFourierFunctorSquares (pasteFourierFunctorSquares (pasteFourierFunctorSquares proj tensor) shriek)
    ((D (e).hom).commShiftIso (m : ℤ))
  let T := fieldCoordinateFourier k Ω m Λ ψ B o jΩ
  let cancel : (D (e).inv) ⋙ (D (e).hom) ≅ 𝟭 _ :=
    (etaleModuleDerivedInverseImagePlusCompIsoAny Λ (e).hom (e).inv).symm ≪≫
      eqToIso (congrArg (fun f => D f) (e).hom_inv_id) ≪≫ etaleModuleDerivedInverseImagePlusIdIso Λ _
  exact Functor.isoWhiskerLeft (D (e).inv) integral ≪≫ Functor.isoWhiskerRight cancel T ≪≫ T.leftUnitor

/-- Arithmetic Fourier commutes with pullback to the coordinate integral over
Ω, with the original k-character and independent compactifications. -/
def normalizedVectorFourier_fieldCoordinateBaseChangeIso (j : CompactificationOf (Over.mk (π k)))
    (jΩ : CompactificationOf (Over.mk (π Ω))) :
    normalizedVectorTransform k m Λ ψ B o j ⋙ (D (fourierFieldBaseMap k Ω m)) ≅
      (D (fourierFieldBaseMap k Ω m)) ⋙ fieldCoordinateFourier k Ω m Λ ψ B o jΩ :=
  normalizedVectorFourier_fieldBaseChangeIso Λ k m ψ B o Ω j ≪≫
    Functor.isoWhiskerLeft _ (fieldVectorFourier_coordinateIso k Ω m Λ ψ B o j jΩ)

end DimensionGrowth.Fourier
