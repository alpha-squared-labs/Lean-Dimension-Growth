/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierSignedLissityWitness
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilBoundarySmoothCharts
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.PhaseFamilies.WeilPhaseRelativeKunneth

/-! The inverse-coordinate graph and the original principal open over their common affine base. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open BettiPhaseGraph EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Coordinate algebra of the closed inverse-coordinate graph inside the
affine line over the original equation algebra. -/
abbrev inverseCoordinateRing {A : Type} [CommRing A] (d : A) :=
  MvPolynomial Unit A ⧸ Ideal.span ({MvPolynomial.C d * MvPolynomial.X () - 1} : Set (MvPolynomial Unit A))

variable {A : Type} [CommRing A] (d : A)
local notation "Q" => inverseCoordinateRing d
local notation "L" => Localization.Away d

/-- The inverse-coordinate quotient and the original localization carry
the same A-algebra structure. -/
def inverseCoordinateEquiv : inverseCoordinateRing d ≃ₐ[A] Localization.Away d :=
  IsLocalization.Away.mvPolynomialQuotientEquiv _ d

instance inverseCoordinate_isLocalization : IsLocalization.Away d (inverseCoordinateRing d) :=
  IsLocalization.isLocalization_of_algEquiv _ (inverseCoordinateEquiv d).symm

/-- The isomorphism is over the original affine scheme, including its
nilpotents. A further parameter projection can be composed on both sides. -/
def inverseCoordinateOpenIso : Scheme.Opens.toScheme (X:=Spec (.of A)) (PrimeSpectrum.basicOpen d) ≅ Spec (.of (inverseCoordinateRing d)) :=
  basicOpenIsoSpecAway (R:=.of A) d ≪≫ Scheme.Spec.mapIso (inverseCoordinateEquiv d).toRingEquiv.toCommRingCatIso.op

@[reassoc] theorem inverseCoordinateOpenIso_over :
    (inverseCoordinateOpenIso d).hom ≫ Spec.algebraMap A (inverseCoordinateRing d) =
      Scheme.Opens.ι (X:=Spec (.of A)) (PrimeSpectrum.basicOpen d) := by
  change ((basicOpenIsoSpecAway (R:=.of A) d).hom ≫ Spec.map (CommRingCat.ofHom (inverseCoordinateEquiv d).toRingHom)) ≫ _ = _
  rw [Category.assoc,show Spec.map (CommRingCat.ofHom (inverseCoordinateEquiv d).toRingHom) ≫ Spec.algebraMap A (Q) =
    Spec.algebraMap A (L) by
      unfold Spec.algebraMap
      rw [←Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (inverseCoordinateEquiv d).commutes))]
  exact basicOpenIsoSpecAway_hom_SpecMap (R:=.of A) d

/-- At every coefficient specialization the inverse-coordinate graph has
one lift precisely when the designated denominator is nonzero. -/
theorem inverseCoordinate_geometricPoints {K : Type} [Field K] (f : A →+* K) :
    f d ≠ 0 ↔ ∃! b : inverseCoordinateRing d →+* K,b.comp (algebraMap A (inverseCoordinateRing d)) = f := by
  constructor
  · intro nz
    let b := IsLocalization.Away.lift (S:=Q) (g:=f) d (isUnit_iff_ne_zero.mpr nz)
    refine ⟨b,RingHom.ext (fun _ ↦ IsLocalization.Away.lift_eq (hg:=isUnit_iff_ne_zero.mpr nz) ..),fun t ht ↦ ?_⟩
    apply IsLocalization.ringHom_ext (Submonoid.powers d)
    ext x
    exact (DFunLike.congr_fun ht x).trans (IsLocalization.Away.lift_eq (hg:=isUnit_iff_ne_zero.mpr nz) ..).symm
  · rintro ⟨b,h,_⟩
    have unit := (IsLocalization.Away.algebraMap_isUnit (S:=Q) d).map b
    exact (DFunLike.congr_fun h d) ▸ unit.ne_zero

end DimensionGrowth.Fourier
