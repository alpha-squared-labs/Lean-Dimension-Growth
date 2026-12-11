/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityAffinePivotCohomology
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityUnitChartExcision

/-! The compactification of a first-unit affine chart induced by a single
proper model of the original affine chart, over the same base field. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleBaseChange
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
variable {K : Type} [Field K] {m f : ℕ} (D : Chart K m) (v : Fin f → Poly K m)

abbrev affineChartStructuralMap (f : ℕ) : affineFreeChart D f ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.C : chartRing D →+* Poly (chartRing D) f)) ≫
    Spec.map (CommRingCat.ofHom ((chartMap D).comp MvPolynomial.C))

variable (i : Fin f)
local notation "L" => earlierSlopes v i
local notation "P" => chartAppendEquations D (L)
local notation "U" => unitChart D v i
local notation "c" => affineClosedPivot D f (L)
local notation "u" => affineOpenPivot (P) f (v i)
local notation "O" => affinePivotOpen D f (v i)
local notation "a" => ((c) ⁻¹ᵁ (O)).ι
local notation "e" => affineUnitStratumIso D v i

/-- The closed and principal-open coordinate maps preserve the base field. -/
theorem affineUnitStratum_over : (u) ≫ (c) ≫ affineChartStructuralMap D f = affineChartStructuralMap (U) f := by
  unfold affineChartStructuralMap affineOpenPivot affineClosedPivot
  simp only [←Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change MvPolynomial.map (σ := Fin f) (chartOpenMap (P) (v i)) (MvPolynomial.map (chartClosedMap D (L))
    (MvPolynomial.C (chartMap D (MvPolynomial.C x)))) = MvPolynomial.C (chartMap (U) (MvPolynomial.C x))
  rw [MvPolynomial.map_C,MvPolynomial.map_C,chartClosedMap_apply,chartOpenMap_apply]
  rfl

variable (C : TauCeti.Compactification (affineChartStructuralMap D f))

/-- Close the prefix scheme inside the original proper model, then use the
actual unit-chart coordinate isomorphism for the remaining open immersion. -/
@[no_expose] def affineUnitCompactification : TauCeti.Compactification (affineChartStructuralMap (U) f) := by
  let h := (c) ≫ C.j
  let j := (e).hom ≫ (a) ≫ h.toImage
  let p := h.imageι ≫ C.p
  apply TauCeti.Compactification.ofHom j p
  change (e).hom ≫ (a) ≫ h.toImage ≫ h.imageι ≫ C.p = _
  rw [←Category.assoc h.toImage,h.toImage_imageι]
  change (e).hom ≫ (a) ≫ ((c) ≫ C.j) ≫ C.p = _
  rw [Category.assoc (c),C.obj.ι_π,←Category.assoc (e).hom,affineUnitStratumIso_fac,affineUnitStratum_over]

/-- The original localization groups in the induced proper model of the unit coordinates. -/
@[no_expose] def affineUnitCompactGroups {J : Type} [SmallCategory J] {R : Type} [CommRing R]
    (T : J ⥤ EtaleLinearHom.ModSheaf (affineFreeChart D f) R) (d : ℕ) :
    (orderedBoundaryDiagram (((L).map (affinePivotOpen D f)).map (fun A ↦ C.j ''ᵁ A)) (T ⋙ extensionByZero C.j R) ⋙
      etaleModuleOpenRestriction (C.j ''ᵁ (O)).ι R ⋙ extensionByZero (C.j ''ᵁ (O)).ι R) ⋙ fourierModuleCohomologyFunctor C.Xbar R d ≅
      (T ⋙ arithmeticPullback ((u) ≫ (c)) (ModuleCat.{0} R)) ⋙
        fourierCompactModuleFunctor (affineUnitCompactification D v i C).j R d :=
  affineUnitStratumCohomology D v C.j T i d

end DimensionGrowth.EndpointOrthogonality
