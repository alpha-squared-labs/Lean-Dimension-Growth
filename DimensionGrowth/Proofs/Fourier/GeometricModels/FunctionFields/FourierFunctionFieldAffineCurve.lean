/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.FunctionFields.FourierFunctionFieldBinaryBound
public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffineLineFieldBound
public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierPlaneClosedStalks

/-! Ordinary binary étale cohomology of affine curves over algebraic extensions
of geometric rational function fields, as needed at the puncture in Stacks 0F0V. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Polynomial
namespace DimensionGrowth
open EtaleCompactSections
open scoped EtaleCompactSections.BoundaryCoefficients
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable (k E : Type) [Field k] [IsAlgClosed k] [NeZero (2 : k)] [Field E]
    [Algebra (RatFunc k) E] [Algebra.IsAlgebraic (RatFunc k) E]
local notation "X" => Spec (.of E)
include k in
/-- A finite model of the affine line over an algebraic extension of a geometric
function field has small binary-power cohomology zero in every degree above two. -/
theorem fourierFunctionField_finiteLine {Y : Scheme.{0}} (p : Y ⟶ Spec (.of (Polynomial E))) [IsFinite p]
    {R : Type} [CommRing R] (F : Sheaf Y.smallEtaleTopology (ModuleCat.{0} R)) (a n : ℕ)
    (ann : ((2^a : ℕ) : R) = 0) (high : 2 < n) : Subsingleton (Sheaf.H.{0} (underlyingAbelian F) n) := by
  let b := Spec.map (CommRingCat.ofHom ((algebraMap (RatFunc k) E).comp (algebraMap k (RatFunc k))))
  let π := p ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : E →+* Polynomial E))
  let D := EtaleBaseChange.push π R
  let G (S : Scheme.{0}) := (sheafSections S.smallEtaleTopology (ModuleCat.{0} R)).obj (op (baseObject S))
  have := EtaleNearbyCycles.pullback_finiteLimits (R := R) π
  have : D.PreservesInjectiveObjects := Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    ((etaleBaseChange π).sheafAdjunctionContinuous _ (X).smallEtaleTopology Y.smallEtaleTopology)
  let e : (etaleBaseChange π).obj (baseObject (X)) ≅ baseObject Y :=
    MorphismProperty.Over.isoMk (asIso (pullback.snd (𝟙 (X)) π)) (Category.comp_id _)
  let cf : D ⋙ G (X) ≅ G Y := (sheafSections Y.smallEtaleTopology (ModuleCat.{0} R)).mapIso e.op.symm
  have zero : IsZero (((D ⋙ G (X)).rightDerived n).obj F) := by
    apply fourierCompositeCohomology_zero
    intro q hq
    by_cases low : q ≤ 1
    · have ar := fourierModuleCohomology_zero_of_annihilator ((D.rightDerived q).obj F)
        ((fourierFunctionField_binaryBound k E).pow a) (coefficientAnnihilator_of_ring _ ann)
        (q := n-q) (by omega)
      exact ModuleCat.isZero_iff_subsingleton.mpr (EndpointOrthogonality.geometricModuleDerivedSections _ (n-q)).addCommGroupIsoToAddEquiv.injective.subsingleton
    · have rel : IsZero ((D.rightDerived q).obj F) := by
        apply EtaleLinearHom.geometricStalks_conservative.isZero_iff.mpr
        intro x
        exact fourierFiniteModel_genericStalk b p (geometricPoint x) (Subsingleton.elim _ _) a q (by omega) F (coefficientAnnihilator_of_ring _ ann)
      cases diff : n-q with
      | zero => exact ((G (X)).map_isZero rel).of_iso ((G (X)).rightDerivedZeroIsoSelf.app _)
      | succ m =>
        have := rel.injective
        exact (G (X)).isZero_rightDerived_obj_injective_succ _ _
  have z := zero.of_iso (((Functor.rightDerivedIsoOfNatIso cf n).app F).symm)
  have van := ModuleCat.isZero_iff_subsingleton.mp z
  exact (EndpointOrthogonality.geometricModuleDerivedSections F n).addCommGroupIsoToAddEquiv.symm.injective.subsingleton

include k in
/-- All binary-power torsion étale abelian sheaves on an affine curve of finite type
over an algebraic extension of k(t) vanish above degree two. -/
theorem fourierFunctionField_affineCurveBound {Y : Scheme.{0}} [IsAffine Y] (f : Y ⟶ (X)) [LocallyOfFiniteType f]
    (dim : topologicalKrullDim Y ≤ 1) (a : ℕ) : FourierAnnihilatorBound Y (2^a) 2 := by
  have line : FourierAnnihilatorBound (Spec (.of E[X])) 2 2 := by
    apply fourierLine_bound_of_field_and_finiteModels E 1 (fourierFunctionField_binaryBound k E)
    intro T p _ _
    let F := (constantSheaf T.smallEtaleTopology (ModuleCat.{0} (ZMod 2))).obj (ModuleCat.of (ZMod 2) (ZMod 2))
    have van := fourierFunctionField_finiteLine k E p F 1 3 (by simpa only [pow_one] using ZMod.natCast_self 2) (by decide)
    exact (fourierFiniteModel_constantCohomology T 3).symm.injective.subsingleton
  obtain ⟨i,le,π,fin,_⟩ := EtaleNearbyCycles.finiteProjection_to_affineSpace f 1 dim
  let φ := (MvPolynomial.killCompl (R := E) (Fin.castLE_injective le)).toRingHom
  let j := Spec.map (CommRingCat.ofHom φ)
  have : IsClosedImmersion j := IsClosedImmersion.spec_of_surjective _ fun P ↦
    ⟨MvPolynomial.rename (Fin.castLE le) P,MvPolynomial.killCompl_rename_app _ P⟩
  let e := Scheme.Spec.mapIso (MvPolynomial.uniqueAlgEquiv E (Fin 1)).toRingEquiv.toCommRingCatIso.symm.op
  exact (((line.finite e.hom).finite j).finite π).pow a
end DimensionGrowth
