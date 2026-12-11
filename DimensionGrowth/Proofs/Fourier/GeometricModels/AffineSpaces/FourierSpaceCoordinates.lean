/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.Convolution.FourierConvolutionFibre
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierVectorUnitChart

/-! Successive Cartesian affine-line projections in the standard polynomial
model, with their composites over the original affine base. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k A : Type) [Field k] [CommRing A] [Algebra k A]
local notation "V" m => Spec (.of (MvPolynomial (Fin m) A))
local notation "p" m => Spec.map (CommRingCat.ofHom (MvPolynomial.C : A →+* MvPolynomial (Fin m) A))
local notation "π" => Spec.algebraMap k A

/-- The finite-coordinate model for affine zero-space projects isomorphically
onto the specified base. -/
instance vectorZeroProjection_isIso : IsIso (Spec.map (CommRingCat.ofHom (MvPolynomial.C : A →+* MvPolynomial (Fin 0) A))) := by
  have : IsIso (CommRingCat.ofHom (MvPolynomial.C : A →+* MvPolynomial (Fin 0) A)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (MvPolynomial.isEmptyAlgEquiv A (Fin 0)).symm.bijective
  infer_instance

/-- Affine (m+1)-space is a Cartesian line over affine m-space, and the
composite remains the standard polynomial structure map to the chosen base. -/
theorem vectorSuccessor_line (m : ℕ) :
    ∃ (g : (V (m+1)) ⟶ (V m)) (t : (V (m+1)) ⟶ Spec (.of (Polynomial k))),
      IsPullback t g (affineLineStructureMap k) ((p m) ≫ (π)) ∧ g ≫ (p m) = (p (m+1)) := by
  let R := MvPolynomial (Fin m) A
  let e := (MvPolynomial.finSuccEquiv A m).symm
  let b := Spec.map (CommRingCat.ofHom e.toRingHom)
  have : IsIso (CommRingCat.ofHom e.toRingHom) := (ConcreteCategory.isIso_iff_bijective _).mpr e.bijective
  have : IsIso b := inferInstanceAs (IsIso (Spec.map (CommRingCat.ofHom e.toRingHom)))
  let r := EndpointOrthogonality.standardCompactLineProjection R
  let u := Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k R)))
  have str : (p m) ≫ (π) = Spec.algebraMap k R := by
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq k A R).symm)
  have sq : IsPullback u r (affineLineStructureMap k) ((p m) ≫ (π)) := by
    rw [str]
    exact TauCeti.AlgebraicGeometry.isPullback_SpecMap_polynomial k R
  refine ⟨b ≫ r,b ≫ u,IsPullback.of_iso_pullback ?_ (asIso b ≪≫ sq.isoPullback) ?_ ?_,?_⟩
  · exact ⟨by rw [Category.assoc,sq.w,Category.assoc]⟩
  · simp [Category.assoc]
  · simp [Category.assoc]
  · change (Spec.map _ ≫ Spec.map _) ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (MvPolynomial.finSuccEquiv_comp_C_eq_C m))

end DimensionGrowth.Fourier
