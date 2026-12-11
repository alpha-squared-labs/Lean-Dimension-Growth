/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.SmoothModels.WeilProjectiveBoundaryChart

/-! Simultaneous local equations of the two global marked hyperplanes
in the biprojective ambient used for the phase cover. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
open Stacks.SectionsToProjectiveSpace
namespace DimensionGrowth.WeilDeformation
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local implicit_reducible] projectiveSpaceAtUniverse AffineSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (R : Type) [CommRing R] (n : ℕ) (i : Fin (n+1)) (j : Fin 2)
local notation "T₀" => Poly R n
local notation "S₀" => Spec (CommRingCat.of R)
local notation "P₀" => projectiveSpaceOver n (S₀)
local notation "W₀" => projectiveSpaceOver 1 (P₀)
local notation "a₀" => affineProjectiveCoordinates n i (finSuccAboveEquiv i) R
local notation "b₀" => projectiveSpaceOver.affineChart 1 j (finSuccAboveEquiv j) (P₀)

private instance spatialOpen : IsOpenImmersion (a₀) := by unfold affineProjectiveCoordinates; infer_instance
private instance rootChartLiftOpen : IsOpenImmersion (AffineSpace.map (Fin 1) (a₀)) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (AffineSpace.isPullback_map (n := Fin 1) (a₀)).flip inferInstance

/-- Product of the selected standard charts of ℙⁿ and ℙ¹. -/
abbrev biprojectiveChart := (AffineSpace.SpecIso (Fin 1) (.of (T₀))).inv ≫
  AffineSpace.map (Fin 1) (a₀) ≫ (b₀)

instance : IsOpenImmersion (biprojectiveChart R n i j) := by unfold biprojectiveChart; infer_instance

private theorem biprojectiveChart_spatial : biprojectiveChart R n i j ≫ ((W₀) ↘ (P₀)) =
    Spec.algebraMap (T₀) (Poly (T₀) 1) ≫ (a₀) := by
  simp only [biprojectiveChart,Category.assoc,projectiveSpaceOver.affineChart_over,AffineSpace.map_over,
    AffineSpace.SpecIso_inv_over_assoc]
  rfl

private theorem biprojectiveChart_rootIntegral :
    biprojectiveChart R n i j ≫ projectiveSpaceOver.toIntegralAtUniverse 1 (P₀) =
      affineProjectiveCoordinates 1 j (finSuccAboveEquiv j) (T₀) ≫
        projectiveSpaceOver.toIntegralAtUniverse 1 (Spec (.of (T₀))) := by
  simp only [biprojectiveChart,affineProjectiveCoordinates,Category.assoc,projectiveSpaceOver.affineChart_toIntegralAtUniverse,
    AffineSpace.map_toSpecMvPoly_assoc]

/-- The image of a product chart is the intersection of the root chart
and the inverse image of the spatial chart. -/
theorem biprojectiveChart_range : (biprojectiveChart R n i j).opensRange =
    projectiveSpaceOver.standardChart 1 (P₀) j ⊓ ((W₀) ↘ (P₀)) ⁻¹ᵁ projectiveSpaceOver.standardChart n (S₀) i := by
  let a := a₀
  let b := b₀
  let t := AffineSpace.map (Fin 1) a
  let π := (AffineSpace (Fin 1) (P₀) ↘ (P₀))
  have ha : a.opensRange = projectiveSpaceOver.standardChart n (S₀) i := by
    rw [Scheme.Hom.opensRange_comp_of_isIso,projectiveSpaceOver.opensRange_affineChart]
  have hb : b.opensRange = projectiveSpaceOver.standardChart 1 (P₀) j := projectiveSpaceOver.opensRange_affineChart ..
  have sq := (AffineSpace.isPullback_map (n := Fin 1) a).flip
  have ht : t.opensRange = π ⁻¹ᵁ a.opensRange := by
    have eq : (sq.isoPullback.hom ≫ CategoryTheory.Limits.pullback.snd a π).opensRange =
        π ⁻¹ᵁ a.opensRange := by
      rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Hom.opensRange_pullbackSnd]
    have comp : sq.isoPullback.hom ≫ CategoryTheory.Limits.pullback.snd a π = t := sq.isoPullback_hom_snd
    simpa only [comp] using eq
  change (_ ≫ t ≫ b).opensRange = _
  rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Hom.opensRange_comp, ht, ← hb, ← ha]
  have commutes : b ≫ ((W₀) ↘ (P₀)) = π := projectiveSpaceOver.affineChart_over ..
  rw [← commutes, Scheme.Hom.comp_preimage, Scheme.Hom.image_preimage_eq_opensRange_inf]

/-- On a product chart meeting both hyperplanes, their true reduced
ideals pull back to (xₛ) and (w), respectively. -/
theorem biprojectiveMarkedHyperplanes [IsDomain R] (s : Fin n) (t : Fin 1) :
    let U := (W₀ ↘ P₀) ⁻¹ᵁ projectiveSpaceOver.standardChart n (S₀) ((finSuccAboveEquiv i) s).val
    let V := projectiveSpaceOver.standardChart 1 (P₀) ((finSuccAboveEquiv j) t).val
    let u := biprojectiveChart R n i j
    (Scheme.IdealSheafData.vanishingIdeal U.compl).comap u = affineBoundaryIdeal (Ideal.span {(C (X s) : Poly (T₀) 1)}) ∧
      (Scheme.IdealSheafData.vanishingIdeal V.compl).comap u = affineBoundaryIdeal (Ideal.span {(X t : Poly (T₀) 1)}) := by
  intro U V u
  constructor
  · apply openBoundaryPrime U u ((MvPolynomial.prime_C_iff _).mpr prime_X)
    change (u ≫ ((W₀) ↘ (P₀))) ⁻¹ᵁ (projectiveSpaceOver.standardChart n (S₀) ((finSuccAboveEquiv i) s).val) = _
    rw [biprojectiveChart_spatial]
    change Spec.algebraMap (T₀) (Poly (T₀) 1) ⁻¹ᵁ ((a₀) ⁻¹ᵁ (projectiveSpaceOver.standardChart n (S₀) ((finSuccAboveEquiv i) s).val)) = _
    rw [projectiveBoundaryBasicOpen,SpecMap_preimage_basicOpen]
    rfl
  · apply openBoundaryPrime V u prime_X
    let p := projectiveSpaceOver.toIntegralAtUniverse 1 (P₀)
    let G := Proj.basicOpen (coordGrading.{0} 1) (X ((finSuccAboveEquiv j) t).val)
    change (u ≫ p) ⁻¹ᵁ G = _
    rw [biprojectiveChart_rootIntegral]
    exact projectiveBoundaryBasicOpen 1 j (finSuccAboveEquiv j) (T₀) t

end DimensionGrowth.WeilDeformation
