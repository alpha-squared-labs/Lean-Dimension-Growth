/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionIncidenceCoordinates
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceBaseChangeProjectiveFiber
import StacksFrontier.AlgebraicGeometry.ProjModelStructureMap.ComparisonNatural
import StacksFrontier.AlgebraicGeometry.ProjBaseChange.IsIso
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.AffineSpaceSmooth
import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilUniversalPhaseFibre

/-! Cartesian charts of the universal affine hyperplane over the space of
parameters, with the structure morphisms used for relative compact support. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open Stacks.ProjectiveCohomology Stacks.AlgebraicGeometry.ProjPolyChart
namespace DimensionGrowth.BettiIncidenceBaseChange
attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option maxHeartbeats 120000

variable {d : ℕ} (j : Fin (d+1)) (a : Fin d ≃ {z : Fin (d+1) // z ≠ j})
variable (R : Type) [CommRing R]

theorem indexedChart_structure :
    indexedChart j a R ≫ projModelToSpec R d = Spec.algebraMap R (MvPolynomial (Fin d) R) := by
  rw [← projToSpecCoeff_eq_projModelToSpec, indexedChart, Category.assoc,
    Stacks.AlgebraicGeometry.ProjBaseChange.awayι_comp_projToSpecCoeff]
  unfold Spec.algebraMap
  rw [← Spec.map_comp]
  refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r ↦ ?_))
  change rename a.symm (chartRetract R d j (coeffToAway R d j r)) = C r
  rw [← chartHom_C, show chartRetract R d j (chartHom R d j (C r)) = C r from
    DFunLike.congr_fun (chartRetract_comp_chartHom R d j) (C r)]
  simp

variable {R} {S : Type} [CommRing S] (φ : R →+* S)

theorem indexedChart_baseChange :
    indexedChart j a S ≫ projModelMap d φ = Spec.map (CommRingCat.ofHom (MvPolynomial.map φ)) ≫ indexedChart j a R := by
  apply indexedChart_naturality j a j a (polyGradedMap (Fin (d+1)) φ) (irrelevant_le_map_polyGradedMap _ φ)
  · exact MvPolynomial.map_X _ _
  · apply MvPolynomial.ringHom_ext
    · intro r; simp [indexedDehom,polyGradedMap]
    · intro z
      by_cases h : z = j
      · subst z; simp [indexedDehom,polyGradedMap]
      · simp [indexedDehom,polyGradedMap,setOneHom_X_ne R d j ⟨z,h⟩,setOneHom_X_ne S d j ⟨z,h⟩]

theorem indexedChart_baseChange_isPullback :
    IsPullback (indexedChart j a S) (Spec.map (CommRingCat.ofHom (MvPolynomial.map φ)))
      (projModelMap d φ) (indexedChart j a R) := by
  apply IsPullback.of_right _ (indexedChart_baseChange j a φ) (isPullback_projModelToSpec R S d φ)
  rw [indexedChart_structure, indexedChart_structure]
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (Stacks.AlgebraicGeometry.ProjBaseChange.isPushout_mvPolynomial_map φ (Fin d))

variable (e : Fin (d+1) ≃ Option (Fin d)) (u : Fin (d+1) → R)
local notation "sec" => Spec.map (CommRingCat.ofHom (sectionAffineMap j a e u).toRingHom)

theorem sectionAffine_structure :
    sec ≫ Spec.algebraMap R (MvPolynomial (Fin (d+1)) R) = Spec.algebraMap R (MvPolynomial (Fin d) R) := by
  unfold Spec.algebraMap
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext ((sectionAffineMap j a e u).comp_algebraMap))

instance sectionAffine_closed : IsClosedImmersion (sec) :=
  MorphismProperty.of_isPullback (sectionAffineMap_isPullback j a e u).flip inferInstance

theorem sectionAffine_baseChange :
    IsPullback (Spec.map (CommRingCat.ofHom (sectionAffineMap j a e (φ ∘ u)).toRingHom))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.map φ)))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.map φ))) (sec) := by
  have comm : Spec.map (CommRingCat.ofHom (sectionAffineMap j a e (φ ∘ u)).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.map φ)) =
      Spec.map (CommRingCat.ofHom (MvPolynomial.map φ)) ≫ (sec) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun P ↦ (sectionAffineMap_changeCoefficients j a e u φ P).symm))
  let sq (n : ℕ) := (isPullback_SpecMap_of_isPushout _ _ _ _ (Stacks.AlgebraicGeometry.ProjBaseChange.isPushout_mvPolynomial_map φ (Fin n)))
  apply IsPullback.of_right _ comm (sq (d+1))
  change IsPullback (_ ≫ Spec.algebraMap S (MvPolynomial (Fin (d+1)) S)) _ _ (_ ≫ Spec.algebraMap R (MvPolynomial (Fin (d+1)) R))
  rw [sectionAffine_structure,sectionAffine_structure]
  exact sq d

end DimensionGrowth.BettiIncidenceBaseChange
