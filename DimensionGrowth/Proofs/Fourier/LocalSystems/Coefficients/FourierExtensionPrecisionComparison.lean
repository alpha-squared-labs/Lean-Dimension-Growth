/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierExtensionIntegerLevels
import all DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.Transforms.FourierKernelReduction
import all DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.Transforms.FourierTransformReduction

/-! The scalar reduction square for the normalized Fourier integral on the full
integer ring of any finite coefficient extension containing the character. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  Stacks.ArtinSchreier Stacks.EtaleCohomology Stacks.DerivedFunctor
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph Stacks.GroupCohomology
attribute [local instance] padicIntAlgebraOfRat
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
  Limits.comp_preservesFiniteLimits Limits.comp_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 300000

variable (B : BigEtaleSite.{0}) {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (E : IntermediateField ℚ_[2] (PadicAlgCl 2)) [FiniteDimensional ℚ_[2] E] (inc : characterCoefficientField ι ψ ≤ E)
local notation "Rₙ" n:arg => extensionIntegerLevel E n
local notation "χ" n:arg => extensionIntegerCharacter ι ψ E inc n

omit [FiniteDimensional ℚ_[2] E] in
private theorem integerPrecisionKernel {r t : ℕ} (le : r ≤ t) (a : Rₙ t) :
    extensionIntegerReduce E le a = 0 ↔ ∃ b, ((2^(r+1):ℕ) : Rₙ t)*b = a :=
  quotient_factor_kernel _ _ _ _ (by rw [Ideal.span_singleton_pow,Nat.cast_pow,Nat.cast_ofNat]) a

private def extensionIntegerVectorKernelCokernel (m : ℕ) {r t : ℕ} (le : r ≤ t)
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X)) :
    cokernel ((2^(r+1):ℕ) • 𝟙 (fourierVectorKernel k m (Rₙ t) (χ t) B o)) ≅
      (etaleModuleRestrictScalars (extensionIntegerReduce E le) _).obj
        (fourierVectorKernel k m (Rₙ r) (χ r) B o) := by
  let A := specObject (Polynomial k) B (schemeSizeBelow_spec_polynomial k B)
  let mon (n : ℕ) := artinSchreierCharacter k (Polynomial k) Polynomial.X (χ n) (affineLineOrigin k) o
  let u (n : ℕ) := isOpen_ker_artinSchreierCharacter k (Polynomial k) Polynomial.X (Rₙ n)
    (χ n) (affineLineOrigin k) o
  let f := extensionIntegerReduce E le
  have cmp (g) : f (mon t g) = mon r g := by
    simp only [mon,artinSchreierCharacter_apply]
    exact extensionIntegerCharacter_reduce ι ψ E inc le _
  let e := characterLineReduction f B A (affineLineOrigin k) (mon t) (mon r) (u t) (u r)
    (2^(r+1)) (Ideal.Quotient.factor_surjective _) (integerPrecisionKernel E le) cmp
  let T := etaleModuleInverseImage.{0,0} (Rₙ t) (fourierVectorPairing k m)
  have := etaleModuleInverseImage_preservesFiniteColimits.{0,0} (Rₙ t) (fourierVectorPairing k m)
  have : T.Additive := etaleModuleInverseImage_additive _ _
  let H := affineLineArtinSchreierSheaf k (Rₙ t) (χ t) B o
  have eq : T.map ((2^(r+1):ℕ) • 𝟙 H) = (2^(r+1):ℕ) • 𝟙 (T.obj H) := by rw [Functor.map_nsmul,T.map_id]
  exact cokernelIsoOfEq eq.symm ≪≫ (PreservesCokernel.iso T _).symm ≪≫ T.mapIso e ≪≫
    (etaleModuleInverseImageRestrictScalars f (fourierVectorPairing k m)).app _

/-- Extension of scalars along an actual precision quotient identifies the
higher and lower vector pairing kernels. -/
def extensionIntegerVectorKernelReduce (m : ℕ) {r t : ℕ} (le : r ≤ t)
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X)) :
    (etaleModuleExtendScalars (extensionIntegerReduce E le) _).obj
        (fourierVectorKernel k m (Rₙ t) (χ t) B o) ≅ fourierVectorKernel k m (Rₙ r) (χ r) B o := by
  have van : ((2^(r+1):ℕ) : Rₙ r) = 0 := by
    rw [←map_natCast (Ideal.Quotient.mk _) _,Ideal.Quotient.eq_zero_iff_mem,
      Ideal.span_singleton_pow,Nat.cast_pow,Nat.cast_ofNat]
    exact Ideal.subset_span (Set.mem_singleton _)
  exact extendScalarsOfCokernel _ _ _ (Ideal.Quotient.factor_surjective _) van _ _
    (extensionIntegerVectorKernelCokernel B ι ψ E inc m le o)

/-- Restriction of scalars commutes naturally with the normalized vector
Fourier transform on all bounded-below complexes. -/
def extensionIntegerVectorTransformRestrict (m : ℕ) {r t : ℕ} (le : r ≤ t)
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
    (j : CompactificationOf (Over.mk (fourierVectorBase k m))) :
    (etaleModuleRestrictScalars (extensionIntegerReduce E le) _).mapDerivedCategoryPlus ⋙
        normalizedVectorTransform k m (Rₙ t) (χ t) B o j ≅
      normalizedVectorTransform k m (Rₙ r) (χ r) B o j ⋙
        (etaleModuleRestrictScalars (extensionIntegerReduce E le) _).mapDerivedCategoryPlus := by
  let φ := extensionIntegerReduce E le
  let D := (etaleModuleRestrictScalars φ (Spec (.of (MvPolynomial (Fin m) k)))).mapDerivedCategoryPlus
  let p := fourierVectorBase k m
  let fst := pullback.fst p p
  let snd := pullback.snd p p
  let jc := j.baseChange (IsPullback.of_hasPullback p p)
  let L (a : ℕ) := fourierVectorKernel k m (Rₙ a) (χ a) B o
  let h (a : ℕ) := fourierVectorKernel_exact k m (Rₙ a) (χ a) B o
  let d₁ := inverseImageSquare φ fst
  let d₂ := derivedTensorSquare φ (L t) (L r) (h t) (h r) (extensionIntegerVectorKernelReduce B ι ψ E inc m le o)
  let d₃ := lowerShriekPlusRestrictScalars φ snd jc
  let core : D ⋙ fourierVectorIntegral k m (Rₙ t) (χ t) B o j ≅
      fourierVectorIntegral k m (Rₙ r) (χ r) B o j ⋙ D :=
    (Functor.isoWhiskerRight d₁ (etaleModuleDerivedTensorRight (Rₙ t) (L t) (h t) ⋙
      derivedLowerShriek.{0,0} snd jc (Rₙ t))) ≪≫
    Functor.isoWhiskerLeft (etaleModuleDerivedInverseImagePlus.{0,0} (Rₙ r) fst)
      (Functor.isoWhiskerRight d₂ (derivedLowerShriek.{0,0} snd jc (Rₙ t)) ≪≫
        Functor.isoWhiskerLeft (etaleModuleDerivedTensorRight (Rₙ r) (L r) (h r)) d₃)
  exact Functor.isoWhiskerRight core _ ≪≫ Functor.isoWhiskerLeft _ (D.commShiftIso (m:ℤ)).symm

/-- The natural square, restricted to bounded constructible complexes. -/
def extensionIntegerBoundedFourierRestrict (m : ℕ)
    (j : CompactificationOf (Over.mk (fourierVectorBase k m))) {r t : ℕ} (le : r ≤ t) :
    let G := boundedConstructibleRestrict (extensionIntegerReduce E le) (Ideal.Quotient.factor_surjective _) k m
    G ⋙ boundedConstructibleVectorTransform k m (Rₙ t) (χ t) B (fourierOriginLift k) j ≅
      boundedConstructibleVectorTransform k m (Rₙ r) (χ r) B (fourierOriginLift k) j ⋙ G := by
  apply ((vectorBoundedConstructible k m (Rₙ t)).fullyFaithfulι.whiskeringRight _).preimageIso
  exact Functor.isoWhiskerLeft (vectorBoundedConstructible k m (Rₙ r)).ι
    (extensionIntegerVectorTransformRestrict B ι ψ E inc m le (fourierOriginLift k) j)

end DimensionGrowth.Fourier
