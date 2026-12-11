/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffineLineBinaryBound
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TopologicalInvarianceCohomology
public import StacksFrontier.AlgebraicGeometry.Morphisms.UniversalHomeomorphism.PurelyInseparableField

/-! Binary affine curve bounds over the separably closed fields that occur
as residue fields of geometric generic points and strict henselizations. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth
open EtaleCompactSections Stacks.EtaleCohomology
open scoped EtaleCompactSections.BoundaryCoefficients
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

/-- Invariance under a universal homeomorphism applies at the coefficient
and Ext universes of the affine induction and preserves the annihilator. -/
theorem FourierAnnihilatorBound.of_universalHomeomorphism {S T : Scheme.{0}}
    (f : T ⟶ S) [UniversalHomeomorphism f] {m d : ℕ} (bound : FourierAnnihilatorBound T m d) :
    FourierAnnihilatorBound S m d := by
  intro F ann q high
  let P := etaleAbelianInverseImage.{0,0} f
  have : P.Additive := etaleAbelianInverseImage_additive.{0,0} f
  have := bound (P.obj F) (coefficientAnnihilator_map P ann) q high
  exact (etaleCohomologyRestrictionMap_bijective_of_universalHomeomorphism.{0,0,1} f F q).injective.subsingleton

/-- The affine curve bound holds over every separably closed field of
characteristic different from two, including imperfect geometric generic fields. -/
theorem fourierSeparableAffineCurve_binaryPowerBound {K : Type} [Field K] [IsSepClosed K] [NeZero (2 : K)]
    {S : Scheme.{0}} [IsAffine S] (p : S ⟶ Spec (.of K)) [LocallyOfFiniteType p]
    (dim : topologicalKrullDim S ≤ 1) (a : ℕ) : FourierAnnihilatorBound S (2^a) 1 := by
  let L := AlgebraicClosure K
  let g := Spec.map (CommRingCat.ofHom (algebraMap K L))
  have : UniversalHomeomorphism g := universalHomeomorphism_specMap_algebraMap K L
  have : UniversalHomeomorphism (pullback.fst p g) :=
    ⟨MorphismProperty.pullback_fst p g (universalHomeomorphism_specMap_algebraMap K L).universally_isHomeomorph⟩
  have : NeZero (2 : L) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap K L)).mpr (NeZero.ne (2 : K))⟩
  have : IsAffineHom p := inferInstance
  have : IsAffine (pullback p g) := isAffine_of_isAffineHom (pullback.snd p g)
  have eq := IsHomeomorph.topologicalKrullDim_eq _ (isHomeomorph_pullbackFst_specMap_algebraMap K L p)
  exact (fourierAffineCurve_binaryPowerBound (pullback.snd p g) (eq.le.trans dim) a).of_universalHomeomorphism
    (pullback.fst p g)

end DimensionGrowth
