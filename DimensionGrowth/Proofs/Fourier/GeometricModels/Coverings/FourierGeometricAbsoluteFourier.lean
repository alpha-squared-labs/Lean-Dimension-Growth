/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricAlgebraicTransform
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricMiddleSupport
import all DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierRationalFieldComparison

/-! Preservation and reflection of geometric perversity and absolute simplicity
for the normalized Fourier transform on algebraic 2-adic isomorphism classes. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
variable (k Ω : Type) [Field k] [Fintype k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [NeZero (2:Ω)]
    [Countable Ω] (m : ℕ) (ι : Coeff →+* ℂ) (B : BigEtaleSite.{0}) (j : CompactificationOf (Over.mk (fourierVectorBase Ω m)))
    (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
local notation "Stage" => FourierCoefficientStage k ι
local notation "D" K:arg => extensionRationalSystems Ω m K
local notation "M" K:arg => extensionRationalMiddle Ω m K
local notation "T" K:arg h:arg => extensionGeometricRationalFourierEquivalence k Ω m K B ι ψ h j odd nt
local notation "mid" K:arg h:arg => extensionGeometricRationalMiddleFourier k Ω m K B ι ψ h j odd nt
local notation "res" h:arg => rationalMiddleCoefficientExtension Ω m h
local notation "A" => geometricAlgebraicRationalComplex k Ω m ι
local notation "F" => geometricAlgebraicRationalFourier k Ω m ι B j ψ odd nt

/-- The normalized geometric middle equivalence preserves and reflects simplicity
even after extending its finite coefficient field by any prescribed amount. -/
theorem geometricMiddleFourier_simple_after_extension {E U : IntermediateField ℚ_[2] (PadicAlgCl 2)}
    [FiniteDimensional ℚ_[2] E] [FiniteDimensional ℚ_[2] U] (h : E ≤ U)
    (inc : characterCoefficientField ι ψ ≤ E) (X : (M E).FullSubcategory) :
    Simple ((res h).obj ((mid E inc).functor.obj X)) ↔ Simple ((res h).obj X) := by
  let i : (res h).obj ((mid E inc).functor.obj X) ≅ (mid U (inc.trans h)).functor.obj ((res h).obj X) :=
    (M U).isoMk (geometricRationalFourier_compare k Ω m h B ι ψ inc j odd nt X.obj).some
  exact (Simple.iff_of_iso i).trans (simple_obj_iff (mid U (inc.trans h)).functor _)

/-- The same comparison for all finite coefficient extensions simultaneously. -/
theorem geometricMiddleFourier_simpleAtAllFiniteExtensions {E : IntermediateField ℚ_[2] (PadicAlgCl 2)}
    [FiniteDimensional ℚ_[2] E] (inc : characterCoefficientField ι ψ ≤ E) (X : (M E).FullSubcategory) :
    simpleAtAllFiniteExtensions Ω m ((mid E inc).functor.obj X) ↔ simpleAtAllFiniteExtensions Ω m X := by
  constructor
  · intro s U _ h
    exact (geometricMiddleFourier_simple_after_extension k Ω m ι B j ψ odd nt h inc X).mp (s U h)
  · intro s U _ h
    exact (geometricMiddleFourier_simple_after_extension k Ω m ι B j ψ odd nt h inc X).mpr (s U h)

omit [Algebra k Ω] [IsAlgClosed Ω] [NeZero (2:Ω)] [Countable Ω] in
private instance (S : Stage) : (geometricStageAbsolutelySimple k Ω m ι S).IsClosedUnderIsomorphisms where
  of_iso {X Y} e s := by
    obtain ⟨hx,s⟩ := s
    have hy := (M S.field).prop_of_iso e hx
    refine ⟨hy,?_⟩
    intro U _ h
    have := s U h
    let i := (M S.field).isoMk (X := ⟨X,hx⟩) (Y := ⟨Y,hy⟩) e
    exact Simple.of_iso ((res h).mapIso i).symm

/-- On countable algebraically closed Ω, in particular the algebraic closure of
the given finite field, Fourier preserves and reflects both geometric predicates. -/
theorem geometricAlgebraicRationalFourier_perverse_iff (x : A) :
    (geometricAlgebraicRationalPerverse k Ω m ι ((F) x) ↔ geometricAlgebraicRationalPerverse k Ω m ι x) ∧
    (geometricAlgebraicRationalSimplePerverse k Ω m ι ((F) x) ↔ geometricAlgebraicRationalSimplePerverse k Ω m ι x) := by
  refine ⟨geometricAlgebraicRationalFourier_property_iff k Ω m ι B j ψ odd nt (fun S ↦ M S.field)
    (fun S X ↦ extensionGeometricRationalMiddle_transform_iff k Ω m S.field B ι ψ (S.contains ψ) j odd nt X) x,?_⟩
  apply geometricAlgebraicRationalFourier_property_iff k Ω m ι B j ψ odd nt
  intro S X
  have eq := extensionGeometricRationalMiddle_transform_iff k Ω m S.field B ι ψ (S.contains ψ) j odd nt X
  constructor
  · rintro ⟨h,s⟩
    exact ⟨eq.mp h,(geometricMiddleFourier_simpleAtAllFiniteExtensions k Ω m ι B j ψ odd nt (S.contains ψ)
      (⟨X,eq.mp h⟩ : (M S.field).FullSubcategory)).mp s⟩
  · rintro ⟨h,s⟩
    exact ⟨eq.mpr h,(geometricMiddleFourier_simpleAtAllFiniteExtensions k Ω m ι B j ψ odd nt (S.contains ψ)
      (⟨X,h⟩ : (M S.field).FullSubcategory)).mpr s⟩

end DimensionGrowth.Fourier
