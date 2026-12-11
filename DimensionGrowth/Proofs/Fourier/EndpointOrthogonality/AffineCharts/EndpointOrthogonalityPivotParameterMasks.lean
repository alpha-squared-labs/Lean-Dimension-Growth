/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityParameterOpenCut
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityAffineChartShift

/-! The inclusion of every pivot stratum respects the original parameter
projection and the pullback of any open in that parameter scheme. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Pullback of the actual cut along a map over a change of parameters. -/
@[no_expose] def pullbackFreeParameterCut {X Y B S : Scheme.{0}} (k : Y ⟶ X) (p : X ⟶ B)
    (v : Y ⟶ S) (b : S ⟶ B) (w : k ≫ p = v ≫ b) (O : B.Opens) (R : Type) [CommRing R] :
    parameterOpenCut (p ⁻¹ᵁ O) R ⋙ arithmeticPullback k (ModuleCat.{0} R) ≅
      arithmeticPullback k (ModuleCat.{0} R) ⋙ parameterOpenCut (v ⁻¹ᵁ (b ⁻¹ᵁ O)) R := by
  have h : k ⁻¹ᵁ (p ⁻¹ᵁ O) = v ⁻¹ᵁ (b ⁻¹ᵁ O) := congrArg (fun u : Y ⟶ B ↦ u ⁻¹ᵁ O) w
  exact pullbackParameterOpenCut k _ R ≪≫ Functor.isoWhiskerLeft _ (eqToIso (congrArg (fun A ↦ parameterOpenCut A R) h))

variable {K : Type} [Field K] {m f : ℕ} (D : Chart K m) (v : Fin f → Poly K m)
local notation "slopesBefore" i:arg => earlierSlopes v i
local notation "prefix" i:arg => chartAppendEquations D (slopesBefore i)

abbrev affineParameterProjection (f : ℕ) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.C : chartRing D →+* Poly (chartRing D) f))

abbrev affineIncidenceParameterInclusion :=
  Spec.map (CommRingCat.ofHom (chartClosedMap D (List.ofFn v)))

abbrev affineUnitParameterInclusion (i : Fin f) :=
  Spec.map (CommRingCat.ofHom (chartOpenMap (prefix i) (v i))) ≫
    Spec.map (CommRingCat.ofHom (chartClosedMap D (slopesBefore i)))

private theorem freeProjection_map {A B : Type} [CommRing A] [CommRing B] (h : A →+* B) (f : ℕ) :
    Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin f) h)) ≫
        Spec.map (CommRingCat.ofHom (MvPolynomial.C : A →+* Poly A f)) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.C : B →+* Poly B f)) ≫ Spec.map (CommRingCat.ofHom h) := by
  rw [←Spec.map_comp,←Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (fun x ↦ MvPolynomial.map_C h x)))

theorem affineIncidenceParameterSquare :
    affineIncidenceInclusion D v ≫ affineParameterProjection D f =
      affineParameterProjection (incidenceChart D v) f ≫ affineIncidenceParameterInclusion D v :=
  freeProjection_map _ _

theorem affineUnitParameterSquare (i : Fin f) :
    (affineOpenPivot (prefix i) f (v i) ≫ affineClosedPivot D f (slopesBefore i)) ≫ affineParameterProjection D f =
      affineParameterProjection (unitChart D v i) f ≫ affineUnitParameterInclusion D v i := by
  let b := chartClosedMap D (slopesBefore i)
  let o := chartOpenMap (prefix i) (v i)
  change (_ ≫ _) ≫ _ = _ ≫ _ ≫ _
  rw [Category.assoc,freeProjection_map b f,← Category.assoc,freeProjection_map o f,Category.assoc]

end DimensionGrowth.EndpointOrthogonality
