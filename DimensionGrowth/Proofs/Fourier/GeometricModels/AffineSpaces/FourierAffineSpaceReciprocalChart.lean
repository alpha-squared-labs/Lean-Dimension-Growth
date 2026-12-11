/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierPuncturedSurfaceBoundary
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CohomologicalDimension.ProjectiveLineCompactification

/-! The actual reciprocal chart of the projective line over affine d-space,
viewed over the parameter line via its last coordinate. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
namespace DimensionGrowth
open EtaleBaseChange EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [Field k] (d : ℕ)
local notation "A" => MvPolynomial (Fin d) k
local notation "B" => Polynomial (MvPolynomial (Fin d) k)
local notation "T" => MvPolynomial (Fin d) (Polynomial k)
local notation "φ" => Polynomial.mapRingHom (MvPolynomial.C : k →+* (A))
local notation "π" => Spec.map (CommRingCat.ofHom (φ))
local notation "p" => Spec.algebraMap (Polynomial k) (T)
local notation "D" => Localization.Away (X : Polynomial k)
local notation "j₀" => Spec.algebraMap (Polynomial k) (D)
local notation "j" => pullback.snd (j₀) (π)
local notation "η" => Spec.algebraMap (Polynomial k) (RatFunc k)

/-- Exchange the parameter with the polynomial coefficient variables. -/
def fourierAffineCoordinates_reorder : (B) ≃ₐ[k] (T) :=
  (MvPolynomial.optionEquivLeft k (Fin d)).symm.trans (MvPolynomial.optionEquivRight k (Fin d))

private theorem reorder_comp : (fourierAffineCoordinates_reorder k d).toRingHom.comp (φ) =
    (MvPolynomial.C : Polynomial k →+* (T)) := by
  apply Polynomial.ringHom_ext
  · intro x
    change fourierAffineCoordinates_reorder k d (Polynomial.map _ (Polynomial.C x)) = _
    rw [Polynomial.map_C]
    simp only [fourierAffineCoordinates_reorder,AlgEquiv.trans_apply,MvPolynomial.optionEquivLeft_symm_C_C,MvPolynomial.optionEquivRight_C]
  · change fourierAffineCoordinates_reorder k d (Polynomial.map _ Polynomial.X) = _
    rw [Polynomial.map_X]
    simp only [fourierAffineCoordinates_reorder,AlgEquiv.trans_apply,MvPolynomial.optionEquivLeft_symm_X,MvPolynomial.optionEquivRight_X_none]

/-- The two ways of ordering the coordinates agree over the parameter line. -/
def fourierAffineCoordinates_reciprocalIso : Spec (.of (T)) ≅ Spec (.of (B)) :=
  Scheme.Spec.mapIso (fourierAffineCoordinates_reorder k d).toRingEquiv.toCommRingCatIso.op

@[reassoc] theorem fourierAffineCoordinates_reciprocalIso_projection :
    (fourierAffineCoordinates_reciprocalIso k d).hom ≫ (π) = (p) := by
  change Spec.map _ ≫ Spec.map _ = _
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (reorder_comp k d))

theorem fourierAffineCoordinates_reciprocalFiniteType : LocallyOfFiniteType (π) := by
  let e := fourierAffineCoordinates_reciprocalIso k d
  have h : e.hom ≫ (π) = (p) := fourierAffineCoordinates_reciprocalIso_projection k d
  have : LocallyOfFiniteType (p) := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType (Polynomial k) (T)))
  rw [show (π) = e.inv ≫ (p) by rw [← h,Iso.inv_hom_id_assoc]]
  infer_instance

/-- In every dimension the generic fibre in the reciprocal chart is affine
d-space over k(v). -/
def fourierAffineCoordinates_reciprocalGenericFibre :
    pullback (η) (π) ≅ Spec (.of (MvPolynomial (Fin d) (RatFunc k))) := by
  let e := fourierAffineCoordinates_reciprocalIso k d
  let u := pullback.map (η) (p) (η) (π) (𝟙 _) e.hom (𝟙 _) (by simp)
    (by simpa [e] using (fourierAffineCoordinates_reciprocalIso_projection k d).symm)
  have : IsIso u := by dsimp [u]; infer_instance
  exact (asIso u).symm ≪≫ pullbackSymmetry (η) (p) ≪≫ fourierAffineCoordinates_baseChangeIso (η) d

/-- The punctured reciprocal chart is exactly the overlap of the two affine
charts of the compactification, with its original gluing morphism. -/
theorem fourierAffineCoordinates_projectiveOverlap :
    ∃ i : pullback (j₀) (π) ⟶ Spec (.of (B)),
      IsPullback (j) i (projectiveLineYChart (A)) (projectiveLineXChart (A)) := by
  let U := LaurentPolynomial (A)
  have : IsLocalization.Away ((φ) X) U := by
    change IsLocalization.Away (Polynomial.map _ (X : Polynomial k)) U
    rw [map_X]
    infer_instance
  let b := IsLocalization.Away.map (D) U (φ) X
  have sq : IsPullback (Spec.map (CommRingCat.ofHom b)) (projectiveLinePuncturedChart (A)) (j₀) (π) := by
    apply IsPullback.flip
    have : IsLocalization ((Submonoid.powers (X : Polynomial k)).map (φ)) U := by rw [Submonoid.map_powers]; infer_instance
    apply isPullback_SpecMap_of_isPushout
    apply CommRingCat.isPushout_of_isLocalization (φ) b _ (Submonoid.powers (X : Polynomial k))
    apply RingHom.ext
    intro x
    simp only [b,IsLocalization.Away.map,RingHom.comp_apply,IsLocalization.map_eq]
  let v := Spec.map (CommRingCat.ofHom (projectiveLineOverlapInverseCoordinate (A)).toRingHom)
  refine ⟨sq.isoPullback.inv ≫ v,(isPullback_projectiveLineCharts' (A)).of_iso sq.isoPullback
    (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ (by simp [v]) (by simp) (by simp)⟩
  simp

end DimensionGrowth
