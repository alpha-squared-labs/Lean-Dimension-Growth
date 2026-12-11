/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceBaseChangePivotSchemes
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiIncidenceBaseChangeProjectiveFiber

/-! The original projective open complement, on a nonleading spatial
pivot, is the pullback of the punctured transverse line. The original
spatial projection and the restriction of this open chart to the geometric
parameter generic fiber are retained. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme MvPolynomial
open Stacks.ProjectiveCohomology Stacks.EtaleCohomology

namespace DimensionGrowth.BettiIncidenceBaseChange

attribute [local instance] MvPolynomial.gradedAlgebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem evalComplement_range (A : Type) [CommRing A] (a : A) :
    Set.range (Spec.algebraMap (Polynomial A) (Localization.Away (Polynomial.X - Polynomial.C a))).base =
      (Set.range (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a))).base)ᶜ := by
  change Set.range (PrimeSpectrum.comap (algebraMap _ _)) = (Set.range (PrimeSpectrum.comap (Polynomial.evalRingHom a)))ᶜ
  rw [PrimeSpectrum.localization_away_comap_range _ (Polynomial.X - Polynomial.C a),
    range_comap_of_surjective _ _ (fun x => ⟨Polynomial.C x, Polynomial.eval_C⟩),
    Polynomial.ker_evalRingHom, PrimeSpectrum.zeroLocus_span, PrimeSpectrum.basicOpen_eq_zeroLocus_compl]

variable (k : Type) [CommRing k] {n : ℕ} (j : Fin (n+1))
local notation "J" => {i : Fin (n+1) // i ≠ j}
local notation "T" => MvPolynomial (Fin (n+1)) k
local notation "S" => MvPolynomial (Option J) k
local notation "A" => MvPolynomial J S
local notation "f" => projectiveChartSolvedCoefficient k j
local notation "ι" => projectiveIncidence (X : Fin (n+1) → T)
local notation "V" => incidenceComplement ι
local notation "b" => pivotAmbient k j
local notation "h" => Spec.algebraMap (Polynomial A) (Localization.Away (Polynomial.X - Polynomial.C f))

/-- The isomorphism from the principal open of the intercept equation onto
the pullback of the original projective hyperplane complement. -/
def pivotOpenIso : Spec (.of (Localization.Away (Polynomial.X - Polynomial.C f))) ≅ ((b) ⁻¹ᵁ V).toScheme :=
  IsOpenImmersion.isoOfRangeEq (h) ((b) ⁻¹ᵁ V).ι <|
    (evalComplement_range A f).trans (incidenceComplement_range (b) (pivotHyperplane k j) ι _
      (pivotHyperplane_isPullback k j).flip).symm

/-- Inclusion in the actual projective hyperplane complement in translated
coordinates. -/
def pivotOpenMap := (pivotOpenIso k j).hom ≫ ((b) ∣_ V)

/-- The punctured chart with its actual map to the projective open complement. -/
theorem pivotOpen_isPullback : IsPullback (pivotOpenMap k j) (h) (V).ι (b) := by
  apply IsOpenImmersion.isPullback
  · rw [pivotOpenMap, Category.assoc, morphismRestrict_ι, ← Category.assoc]
    rw [pivotOpenIso, IsOpenImmersion.isoOfRangeEq_hom_fac]
  · rw [Scheme.Opens.opensRange_ι]
    apply TopologicalSpace.Opens.ext
    rw [Hom.coe_opensRange, ← Scheme.Opens.range_ι ((b) ⁻¹ᵁ V)]
    exact (incidenceComplement_range (b) (pivotHyperplane k j) ι _ (pivotHyperplane_isPullback k j).flip).trans
      (evalComplement_range A f).symm

/-- Both product squares and their identification with the projective
complement. The spatial projection of the ambient map is `pivotAmbient_overSpatial`. -/
theorem projectivePivotComplement_product :
    ∃ e : Spec (.of (Localization.Away (Polynomial.X - Polynomial.C f))) ⟶
      Spec (.of (Localization.Away (Polynomial.X : Polynomial k))),
      IsPullback (Spec.algebraMap A (Polynomial A)) (Spec.map (CommRingCat.ofHom (transverseCoordinate k A f)))
        (Spec.algebraMap k A) (Spec.algebraMap k (Polynomial k)) ∧
      IsPullback (h) e (Spec.map (CommRingCat.ofHom (transverseCoordinate k A f)))
        (Spec.algebraMap (Polynomial k) (Localization.Away (Polynomial.X : Polynomial k))) ∧
      IsPullback (pivotOpenMap k j) (h) (V).ι (b) := by
  obtain ⟨e,sq⟩ := transverseComplement_product k A f
  exact ⟨e, transverseCoordinate_product k A f, sq, pivotOpen_isPullback k j⟩

section Generic

variable (K : Type) [Field K]
local notation "D" => Spec (CommRingCat.of T)
local notation "t" => projModelToSpec T (n+1)
local notation "η" => genericPoint (D)
local notation "sq" => pivotOpen_isPullback k j
local notation "F₁" => localRestriction (b) (t) η
local notation "F₂" => localRestriction (pivotOpenMap k j) ((V).ι ≫ t) η
local notation "I₁" => localRestriction (V).ι (t) η
local notation "V₁" => localSourceMap (b) (pivotOpenMap k j) (V).ι (h) sq (t) η
local notation "cart" => localSourceMap_isPullback (b) (pivotOpenMap k j) (V).ι (h) sq (t) η
local notation "π" => pullback.snd (t) ((D).fromSpecStalk η)

/-- Passage to the generic local ring and any extension of the parameter
function field preserves the chart of the projective open complement. -/
theorem projectivePivotComplement_geometricGeneric [IsDomain k] [Algebra (D).functionField K] :
    let e := Spec.map (CommRingCat.ofHom (algebraMap (D).functionField K))
    IsPullback (SeparableBaseChange.baseChangeMap ((I₁) ≫ π) (F₂) e)
      (geometricSourceMap (D).functionField K (F₁) (F₂) (I₁) (V₁) cart π)
      (SeparableBaseChange.baseChangeMap π (I₁) e) (SeparableBaseChange.baseChangeMap π (F₁) e) :=
  geometricSourceMap_isPullback (D).functionField K (F₁) (F₂) (I₁) (V₁) cart π

end Generic
end DimensionGrowth.BettiIncidenceBaseChange
