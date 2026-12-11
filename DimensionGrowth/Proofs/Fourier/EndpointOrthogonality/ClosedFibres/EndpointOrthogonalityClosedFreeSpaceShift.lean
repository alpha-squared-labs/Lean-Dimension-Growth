/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactLineOverModel
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactPolynomialCoordinates

/-! The geometric closed contribution of all free coordinates, with the
actual residual character and its full finite coefficient action. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleLinearHom
attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (K A : Type) [Field K] [CommRing A] [Algebra K A]
local notation "Apoly" d:arg => Poly A d
local notation "π" d:arg => Spec.map (CommRingCat.ofHom (MvPolynomial.C : A →+* Apoly d))
local notation "g" => Spec.algebraMap K A

theorem polynomialParameter_over (d : ℕ) : (π d) ≫ (g) = Spec.algebraMap K (Apoly d) := by
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq K A (Apoly d)).symm)

private theorem polynomialParameter_finiteType [lt : LocallyOfFiniteType (Spec.algebraMap K A)] (d : ℕ) :
    LocallyOfFiniteType (Spec.algebraMap K (Apoly d)) := by
  have : LocallyOfFiniteType (π d) := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType A (Apoly d)))
  rw [← polynomialParameter_over K A d]
  infer_instance

/-- Product compactification obtained by adjoining one geometric projective
line at a time, on the original multivariate polynomial chart. -/
def freeSpaceLineModel : (d : ℕ) → TauCeti.Compactification (π d)
  | 0 => zeroCoordinateModel A
  | d+1 =>
    (compactLineOverModel K (Apoly d) (g) (freeSpaceLineModel d) (polynomialParameter_over K A d)).precomp
      (polynomialSuccInterior A d) (polynomialSuccInterior_over A d)

variable [IsAlgClosed K] [NeZero (2 : K)] [LocallyOfFiniteType (Spec.algebraMap K A)]
    (a : ℕ) {Λ : Type} [CommRing Λ] [Algebra (ZMod (2^a)) Λ] [Finite Λ]
local notation "M" => ModuleCat.{0} Λ
local notation "Sh" => CategoryTheory.Sheaf (Spec (.of A)).smallEtaleTopology (ModuleCat.{0} Λ)

/-- All free coordinates integrate to the original parameter line in
degree twice the relative dimension on this proper model. -/
@[no_expose] def freeSpaceLineCompactShift (G : Sh) (hG : IsEtaleModuleLine G) (d : ℕ) :
    (chartCompactImage (freeSpaceLineModel K A d) Λ).obj ((arithmeticPullback (π d) M).obj G) ≅
      (DerivedCategory.Plus.singleFunctor Sh (2*d : ℕ)).obj G := by
  induction d with
  | zero => exact zeroCoordinateCompactImage Λ A G
  | succ d ih =>
    have := polynomialParameter_finiteType K A d
    let C := freeSpaceLineModel K A d
    let V := compactLineOverModel K (Apoly d) (g) C (polynomialParameter_over K A d)
    let e := compactInteriorPullbackImage V (polynomialSuccInterior A d) (polynomialSuccInterior_over A d) Λ G
    rw [Nat.mul_succ]
    exact e ≪≫ compactLineOverModel_shift K (Apoly d) (g) C (polynomialParameter_over K A d) a G hG (2*d) ih

end DimensionGrowth.EndpointOrthogonality

namespace DimensionGrowth.Endpoint
open EndpointOrthogonality EtaleCompactSections EtaleLinearHom ArtinSchreierTwist
attribute [local instance] chartCoefficientAlgebra HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n f t : ℕ} (E : Endpoint k n f t)
    (h l : Vec k n) (D : Chart (Alg k) (t+2))
local notation "Z" => incidenceChart D (E.freeCoefficientPolynomial h l)
local notation "R" => chartRing (Z)
local notation "r" => chartMap (Z) (E.scalarSlicePolynomial h l 0)
variable [Nontrivial (chartRing (incidenceChart D (E.freeCoefficientPolynomial h l)))] [NeZero (2 : Alg k)]

/-- On the whole scheme-theoretic incidence chart, integrating the original
phase in its free coordinates yields its residual character in degree 2f. -/
@[no_expose] def closedIncidenceFreeSpace_binaryModuleShift (a : ℕ) {Λ : Type} [CommRing Λ]
    [Algebra (ZMod (2^a)) Λ] [Finite Λ] (ψ : AddChar k Λ) :
    letI : Algebra (Alg k) (R) := ((chartMap (Z)).comp MvPolynomial.C).toAlgebra
    (chartCompactImage (freeSpaceLineModel (Alg k) (R) f) Λ).obj (E.freeChartCharacter h l (Z) Λ ψ) ≅
      (DerivedCategory.Plus.singleFunctor (ModSheaf (Spec (.of (R))) Λ) (2*f : ℕ)).obj
        (characterSheaf (r) (finiteEtale_fibre k _ (r)).1 ψ) := by
  letI : Algebra (Alg k) (R) := ((chartMap (Z)).comp MvPolynomial.C).toAlgebra
  have : LocallyOfFiniteType (Spec.algebraMap (Alg k) (R)) := chartParameter_locallyOfFiniteType (Z)
  let V := freeSpaceLineModel (Alg k) (R) f
  exact (chartCompactImage V Λ).mapIso (E.incidenceChart_characterPullback h l D ψ).symm ≪≫
    freeSpaceLineCompactShift (Alg k) (R) a _ (characterSheaf_isLocallyLine _ _ ψ) f

end DimensionGrowth.Endpoint
