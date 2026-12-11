/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DeligneGeometricCoverFunctions
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! After extending the constants the two arithmetic direct images
are canonically identified using the translation of the two roots.
The same isomorphism is natural in all coefficient modules. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
open scoped TensorProduct
namespace DimensionGrowth.Deligne
open DeckPair
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section ScalarExtension
variable (E Ω R A : Type) [Field E] [Field Ω] [Algebra E Ω] [CommRing R] [Algebra E R]
  [CommRing A] [Algebra R A] [Algebra E A] [IsScalarTower E R A]

abbrev affineScalarProjection (E Ω A : Type) [Field E] [Field Ω] [Algebra E Ω] [CommRing A] [Algebra E A] :=
  Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : A →ₐ[E] Ω ⊗[E] A).toRingHom)

abbrev affineGeometricProjection :=
  Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id Ω Ω) (Algebra.algHom E R A)).toRingHom)

theorem affineGeometricCoverSquare :
    IsPullback (affineGeometricProjection E Ω R A) (affineScalarProjection E Ω A)
      (affineScalarProjection E Ω R) (Spec.algebraMap R A) := by
  apply IsPullback.flip
  apply IsPullback.of_bot _ _ (affineGeometricSquare E Ω R)
  · have field : Spec.algebraMap R A ≫ Spec.algebraMap E R = Spec.algebraMap E A := by
      unfold Spec.algebraMap
      rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq E R A).symm)
    have geom : affineGeometricProjection E Ω R A ≫ Spec.algebraMap Ω (Ω ⊗[E] R) =
        Spec.algebraMap Ω (Ω ⊗[E] A) := by
      unfold affineGeometricProjection Spec.algebraMap
      rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (Algebra.TensorProduct.map (AlgHom.id Ω Ω) (Algebra.algHom E R A)).commutes))
    rw [field,geom]
    exact affineGeometricSquare E Ω A
  · unfold affineGeometricProjection affineScalarProjection Spec.algebraMap
    rw [← Spec.map_comp,← Spec.map_comp]
    apply congrArg Spec.map
    exact CommRingCat.hom_ext (RingHom.ext fun t ↦ rfl)
end ScalarExtension

variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]
  (j : E →ₐ[k] Alg k) (g : k × Bool) (D : DeckTwistCoordinates j g)
  {R : Type} [CommRing R] [Algebra E R] (r s : R)
  [Algebra E (Alg k)] (hj : ∀ u : E, algebraMap E (Alg k) u = j u)
local notation "Ω" => Alg k
local notation "U" => deckPairRing k r s
local notation "W" => affineDeckTwistRing j g D r s
local notation "c" => arithmeticTwistComparison j g D r s hj
local notation "π" A:arg => affineGeometricProjection E Ω R A
local notation "a" => affineScalarProjection E Ω R
local notation "e" => Scheme.Spec.mapIso (c).toRingEquiv.toCommRingCatIso.op

theorem arithmeticTwist_geometricOver : (e).hom ≫ (π U) = (π W) := by
  change Spec.map (CommRingCat.ofHom (c).toRingHom) ≫ _ = _
  unfold affineGeometricProjection
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  let p (A : Type) [CommRing A] [Algebra R A] [Algebra E A] [IsScalarTower E R A] :=
    Algebra.TensorProduct.map (AlgHom.id Ω Ω) (Algebra.algHom E R A)
  change ((c).toAlgHom.comp (p (U))).toRingHom = (p (W)).toRingHom
  apply congrArg AlgHom.toRingHom
  apply Algebra.TensorProduct.ext
  · apply AlgHom.ext
    intro z
    exact (((c).toAlgHom.comp (p (U))).commutes z).trans ((p (W)).commutes z).symm
  · apply AlgHom.ext
    intro z
    change (c) (chart (k := k) (E := E) Ω r s z) = _
    change (c) (chart (k := k) (E := E) Ω r s z) = chart (k := k) (E := E) Ω (r-algebraMap E R D.offset) (algebraMap E R D.scale⁻¹*s) z
    simp only [arithmeticTwistComparison,translateEquiv_apply,translate_chart]

/-- The arithmetic twist and original permutation sheaves on the same
geometric base, compatibly with every coefficient homomorphism. -/
def arithmeticTwist_geometricFunctions (Λ : Type) [CommRing Λ] :
    locallyConstantCoefficient Λ (Spec (.of (U))) ⋙ etaleModuleDirectImage.{0,0} Λ (Spec.algebraMap R (U)) ⋙
      etaleModuleInverseImage.{0,0} Λ (a) ≅
    locallyConstantCoefficient Λ (Spec (.of (W))) ⋙ etaleModuleDirectImage.{0,0} Λ (Spec.algebraMap R (W)) ⋙
      etaleModuleInverseImage.{0,0} Λ (a) := by
  have fin (r' s' : R) : IsFinite (Spec.algebraMap R (deckPairRing k r' s')) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr (deckPairRing_finite k r' s'))
  have := fin r s
  have := fin (r-algebraMap E R D.offset) (algebraMap E R D.scale⁻¹*s)
  exact coverFunctionsBaseChange Λ _ _ _ _ (affineGeometricCoverSquare E Ω R (U)) ≪≫
    coverFunctionsIsoOver Λ _ _ (e) (arithmeticTwist_geometricOver j g D r s hj) ≪≫
    (coverFunctionsBaseChange Λ _ _ _ _ (affineGeometricCoverSquare E Ω R (W))).symm

end DimensionGrowth.Deligne
