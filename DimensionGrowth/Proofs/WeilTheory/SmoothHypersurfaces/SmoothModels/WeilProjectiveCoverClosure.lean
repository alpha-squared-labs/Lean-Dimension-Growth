/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilUniversalCoverOpen
public import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.StandardAffineChart

/-! The closed model of the universal Artin–Schreier cover in the product
of the projective `x`-space and the projective `y`-line. We use the
scheme-theoretic image, so the same cover embeds as a dense open. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open scoped AlgebraicGeometry
namespace DimensionGrowth.WeilDeformation
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev phasePolynomialQuotient {T : Type} [CommRing T] (f : Polynomial T) :
    Poly T 1 →+* AdjoinRoot f :=
  (AdjoinRoot.mk f).comp (MvPolynomial.uniqueAlgEquiv T (Fin 1)).toRingEquiv.toRingHom
abbrev phaseClosedEmbedding {T : Type} [CommRing T] (f : Polynomial T) :
    Spec (.of (AdjoinRoot f)) ⟶ Spec (.of (Poly T 1)) :=
  Spec.map (CommRingCat.ofHom (phasePolynomialQuotient f))
instance {T : Type} [CommRing T] (f : Polynomial T) : IsClosedImmersion (phaseClosedEmbedding f) :=
  IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (phasePolynomialQuotient f))
    ((AdjoinRoot.mk_surjective (g := f)).comp (uniqueAlgEquiv T (Fin 1)).surjective)

variable (R : Type) [CommRing R] (n : ℕ)
local notation "A" => Poly R n
local notation "S₀" => Spec (CommRingCat.of R)
local notation "P₀" => projectiveSpaceOver n (S₀)
/-- The standard affine chart for the spatial polynomial variables. -/
abbrev phaseSpatialChart : Spec (.of (A)) ⟶ (P₀) :=
  (AffineSpace.SpecIso (Fin n) (.of R)).inv ≫ projectiveSpaceOver.affineChart n 0 (finSuccAboveEquiv 0) (S₀)

private theorem phaseSpatialChart_over : phaseSpatialChart R n ≫ ((P₀) ↘ (S₀)) = Spec.algebraMap R (A) := by
  rw [phaseSpatialChart,Category.assoc,projectiveSpaceOver.affineChart_over,AffineSpace.SpecIso_inv_over]
  rfl

variable (h : Polynomial (Poly R n))
local notation "xChartLift" => AffineSpace.map (Fin 1) (phaseSpatialChart R n)
local instance : IsOpenImmersion (xChartLift) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (AffineSpace.isPullback_map (n := Fin 1) (phaseSpatialChart R n)).flip inferInstance

/-- The actual immersion of the affine equation into `ℙ¹` over `ℙⁿ`. -/
abbrev phaseCoverImmersion : Spec (.of (AdjoinRoot h)) ⟶ projectiveSpaceOver 1 (P₀) :=
  (phaseClosedEmbedding h) ≫ (AffineSpace.SpecIso (Fin 1) (.of (A))).inv ≫ (xChartLift) ≫
    projectiveSpaceOver.affineChart 1 0 (finSuccAboveEquiv 0) (P₀)

instance : IsImmersion (phaseCoverImmersion R n h) := by unfold phaseCoverImmersion; infer_instance

/-- The composite to the parameter ring is the original affine projection. -/
theorem phaseCoverImmersion_over : phaseCoverImmersion R n h ≫ (projectiveSpaceOver 1 (P₀) ↘ (P₀)) ≫
    ((P₀) ↘ (S₀)) = Spec.algebraMap (A) (AdjoinRoot h) ≫ Spec.algebraMap R (A) := by
  simp only [phaseCoverImmersion,Category.assoc,projectiveSpaceOver.affineChart_over_assoc,
    AffineSpace.map_over_assoc,AffineSpace.SpecIso_inv_over_assoc]
  rw [← Spec.map_comp_assoc,projectiveSpaceOver.affineChart_over,AffineSpace.SpecIso_inv_over]
  congr 1
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change AdjoinRoot.mk h ((uniqueAlgEquiv (A) (Fin 1)) (algebraMap (A) (Poly (A) 1) x)) = _
  rw [AlgEquiv.commutes]
  rfl

/-- The compactification of this actual cover as a closed subscheme of
the biprojective ambient over its coefficient ring. -/
abbrev phaseCoverClosure := (phaseCoverImmersion R n h).image

/-- The scheme-theoretic closure is proper over the coefficient ring,
and the original affine scheme is a dense open of this model. -/
def phaseProjectiveCompactification [IsNoetherianRing R] : CompactificationOf
    (Over.mk (Spec.algebraMap (A) (AdjoinRoot h) ≫ Spec.algebraMap R (A))) := by
  let i := phaseCoverImmersion R n h
  let g := i.imageι ≫ (projectiveSpaceOver 1 (P₀) ↘ (P₀)) ≫ ((P₀) ↘ (S₀))
  have : QuasiCompact i := quasiCompact_of_noetherianSpace_source _
  have : IsProper ((P₀) ↘ (S₀)) := isProper_projectiveSpaceOver _ _
  have : IsProper (projectiveSpaceOver 1 (P₀) ↘ (P₀)) := isProper_projectiveSpaceOver _ _
  have eq : i.toImage ≫ g = Spec.algebraMap (A) (AdjoinRoot h) ≫ Spec.algebraMap R (A) := by
    rw [show i.toImage ≫ g = i ≫ _ ≫ _ from i.toImage_imageι_assoc _]
    exact phaseCoverImmersion_over R n h
  refine ⟨StructuredArrow.mk (Over.homMk (V := Over.mk g) i.toImage eq), ?_, ?_⟩
  · exact inferInstanceAs (IsOpenImmersion i.toImage)
  · exact inferInstanceAs (IsProper (_ ≫ _ ≫ _))

end DimensionGrowth.WeilDeformation
