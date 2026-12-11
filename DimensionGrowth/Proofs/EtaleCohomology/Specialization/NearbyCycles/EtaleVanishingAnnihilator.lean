/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleNearbyTorsionModule
import StacksFrontier.Homology.DerivedIndexing.Basic

/-! The coefficient exponent on the cohomology sheaves of the specialization
cone, including degree −1 and degree zero. These are the torsion sheaves to
which the support dimension bound is applied in SGA 7 I, Corollary 4.3. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomologicalComplex
namespace DimensionGrowth.EtaleNearbyCycles
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard

variable {R : Type} [CommRing R] {X U Z : Scheme.{0}} (j : U ⟶ X) (i : Z ⟶ X)
  (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) (N : ℕ) (ann : N • 𝟙 F = 0)
local notation "M" => ModuleCat.{0} R
local notation "D" => Sheaf Z.smallEtaleTopology M

include ann in
/-- The original exponent annihilates the nearby cohomology in every
nonnegative degree, even for coefficient sheaves over a characteristic-zero ring. -/
theorem nearbyCohomology_annihilator (q : ℕ) : N • 𝟙 ((nearby j i F).homology (q : ℤ)) = 0 := by
  let P := EtaleBaseChange.push j R
  have : P.Additive := P.additive_of_preserves_binary_products
  have : (P.rightDerived q).Additive := (Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives P).additive q
  let e := nearbyCohomology j i F q
  exact coefficientAnnihilator_epi e.inv (coefficientAnnihilator_map (arithmeticPullback i M)
    (coefficientAnnihilator_map (P.rightDerived q) (coefficientAnnihilator_map (arithmeticPullback j M) ann)))

include ann in
/-- All vanishing cohomology sheaves are killed by exactly the same
annihilator as the initial sheaf. In nonnegative degrees they are quotients
of nearby cohomology; in negative degrees they inject into shifted special
cohomology. -/
theorem vanishingCohomology_annihilator (q : ℤ) : N • 𝟙 ((vanishing j i F).homology q) = 0 := by
  let P := arithmeticPullback i M
  let a := specialization j i F
  let T := DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle a)
  have hT := DerivedCategory.mappingCone_triangle_distinguished a
  let H := DerivedCategory.homologyFunctor D q
  apply coefficientAnnihilator_epi ((DerivedCategory.homologyFunctorFactors D q).app (vanishing j i F)).hom
  change N • 𝟙 (H.obj T.obj₃) = 0
  by_cases neg : q < 0
  · let B := EtaleSpecialization.directImageComplex j ((arithmeticPullback j M).obj F)
    have : B.IsStrictlyGE 0 := by unfold B EtaleSpecialization.directImageComplex; infer_instance
    have : (nearby j i F).IsStrictlyGE 0 := (CochainComplex.isStrictlyGE_iff _ _).mpr
      (fun t ht ↦ P.map_isZero (B.isZero_of_isStrictlyGE 0 t ht))
    have zero : IsZero (H.obj T.obj₂) := ((nearby j i F).isZero_of_isGE 0 q neg).of_iso
      ((DerivedCategory.homologyFunctorFactors D q).app _)
    let δ := DerivedCategory.HomologySequence.δ T q (q+1)
    have : Mono δ := (DerivedCategory.HomologySequence.exact₃ T hT q (q+1)).mono_g (zero.eq_of_src _ _)
    let J := P ⋙ single D (.up ℤ) 0 ⋙ DerivedCategory.Q ⋙ DerivedCategory.homologyFunctor D (q+1)
    have target : N • 𝟙 ((DerivedCategory.homologyFunctor D (q+1)).obj T.obj₁) = 0 := coefficientAnnihilator_map J ann
    apply (cancel_mono δ).mp
    rw [Preadditive.nsmul_comp,Category.id_comp,zero_comp]
    simpa only [Preadditive.comp_nsmul,Category.comp_id,comp_zero] using congrArg (δ ≫ ·) target
  · lift q to ℕ using le_of_not_gt neg
    have zero : IsZero ((DerivedCategory.homologyFunctor D ((q:ℤ)+1)).obj T.obj₁) :=
      (isZero_single_obj_homology (.up ℤ) 0 (P.obj F) ((q:ℤ)+1) (by omega)).of_iso
        ((DerivedCategory.homologyFunctorFactors D _).app _)
    have : Epi (H.map T.mor₂) := (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff T hT q ((q:ℤ)+1)).mpr
      (zero.eq_of_tgt _ _)
    exact coefficientAnnihilator_epi (H.map T.mor₂) (coefficientAnnihilator_epi
      ((DerivedCategory.homologyFunctorFactors D q).app (nearby j i F)).inv (nearbyCohomology_annihilator j i F N ann q))

end DimensionGrowth.EtaleNearbyCycles
