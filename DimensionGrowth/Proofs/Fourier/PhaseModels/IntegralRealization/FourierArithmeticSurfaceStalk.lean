/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffineSurfaceBound
public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierGenericStrictPoint
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FunctionFields.FourierFunctionFieldAffineCurve
public import StacksFrontier.AlgebraicGeometry.Morphisms.Integral.Dimension
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.StalkEquivalence.FieldFiber

/-! Descent of a geometric affine bound to a field of finite binary
cohomological dimension. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth
open EtaleCompactSections EtaleBaseChange
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (E : Type) [Field E] [NeZero (2 : E)]
local notation "S" => Spec (.of E)
local notation "η" => genericPoint (Spec (.of E))
local notation "s" => geometricPoint (η)
local notation "L" => SeparableClosure ((Spec (.of E)).residueField (η))
local notation "B" => etaleCartierRingGerm (s)
local notation "v" => (chartOverCone (s)).pt.hom

omit [NeZero (2 : E)] in
/-- The canonical strict localization at the unique point of a field
is integral and surjective over the original field. -/
private theorem strictField_integral : IsIntegralHom (v) := by
  let z := (Deligne.strictLocalizationPoint (s)).left
  have : IsIso z := fourierGenericStrictPoint_isIso (S)
  have fac : z ≫ (v) = (s) := Over.w (Deligne.strictLocalizationPoint (s))
  have : IsIntegralHom (s) := by
    let κ := (S).residueField (η)
    let φ := CommRingCat.ofHom (algebraMap κ (L))
    have : IsIntegralHom (Spec.map φ) :=
      IsIntegralHom.SpecMap_iff.mpr (Algebra.IsIntegral.isIntegral (R := κ))
    have : IsIso ((S).fromSpecResidueField (η)) := isIso_fromSpecResidueField_of_field E (η)
    exact inferInstanceAs (IsIntegralHom (Spec.map φ ≫ (S).fromSpecResidueField (η)))
  exact ((IsIso.inv_comp_eq z).mpr fac.symm) ▸ (inferInstanceAs (IsIntegralHom (inv z ≫ (s))))

/-- The geometric affine vanishing statement in dimension at most m, uniformly
over separably closed fields of characteristic different from two. -/
def FourierGeometricAffineBound (m : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [IsSepClosed K] [NeZero (2 : K)] {Z : Scheme.{0}} [IsAffine Z]
    (g : Z ⟶ Spec (.of K)) [LocallyOfFiniteType g], topologicalKrullDim Z ≤ m →
      ∀ a, FourierAnnihilatorBound Z (2^a) m

variable {Y : Scheme.{0}} [IsAffine Y] (f : Y ⟶ Spec (.of E)) [LocallyOfFiniteType f]
    {m : ℕ} (geom : FourierGeometricAffineBound m) (dim : topologicalKrullDim Y ≤ m) {Λ : Type} [CommRing Λ]
    (F : Sheaf Y.smallEtaleTopology (ModuleCat.{0} Λ))

include E f geom dim in
private theorem genericStalk_zero (a q : ℕ) (ann : 2^a • 𝟙 F = 0) (high : m < q) :
    IsZero (((Scheme.pointSmallEtale (s)).sheafFiber («A» := ModuleCat.{0} Λ)).obj (((EtaleBaseChange.push f Λ).rightDerived q).obj F)) := by
  let := (fourierGenericGeometricGerm_isField (s) (geometricPoint_image _)).toField
  have : IsSepClosed (B) := fourierGenericGeometricGerm_isSepClosed (s) (geometricPoint_image _)
  let φ : E →+* B := (Spec.preimage (v)).hom
  have : NeZero (2 : B) := ⟨by simpa only [map_ofNat] using (map_ne_zero φ).mpr (NeZero.ne (2 : E))⟩
  have : IsIntegralHom (v) := strictField_integral E
  have : Surjective (v) := ⟨fun x ↦ ⟨IsLocalRing.closedPoint (B), Subsingleton.elim _ _⟩⟩
  let b := pullback.snd (v) f
  have : IsIntegralHom b := MorphismProperty.pullback_snd _ _ (inferInstanceAs (IsIntegralHom (v)))
  have : Surjective b := MorphismProperty.pullback_snd _ _ (inferInstanceAs (Surjective (v)))
  have : IsAffine (pullback (v) f) := isAffine_of_isAffineHom b
  let w : pullback (v) f ⟶ Spec (.of (B)) := pullback.fst (v) f
  have : LocallyOfFiniteType w := MorphismProperty.pullback_fst _ _ (inferInstanceAs (LocallyOfFiniteType f))
  have bound := geom (B) w ((topologicalKrullDim_eq_of_isIntegralHom_of_surjective b).le.trans dim) a
  let H := (arithmeticPullback b (ModuleCat.{0} Λ)).obj F
  have := fourierModuleCohomology_zero_of_annihilator H bound (coefficientAnnihilator_map (arithmeticPullback b (ModuleCat.{0} Λ)) ann) high
  apply IsZero.of_iso _ (strictFibre_qcqsHigherStalk (s) f F q)
  exact ModuleCat.isZero_iff_subsingleton.mpr (EndpointOrthogonality.geometricModuleDerivedSections H q).addCommGroupIsoToAddEquiv.injective.subsingleton

include E f geom dim in
/-- A geometric affine bound in dimension m kills the relative direct images
in degrees above m over any field of characteristic different from two. -/
theorem fourierArithmeticAffine_relativeZero (a q : ℕ) (ann : 2^a • 𝟙 F = 0) (high : m < q) :
    IsZero (((EtaleBaseChange.push f Λ).rightDerived q).obj F) := by
  apply EtaleLinearHom.geometricStalks_conservative.isZero_iff.mpr
  intro x
  let G := ((EtaleBaseChange.push f Λ).rightDerived q).obj F
  let P (z : Spec (.of E)) := IsZero (((Scheme.pointSmallEtale (geometricPoint z)).sheafFiber
    («A» := ModuleCat.{0} Λ)).obj G)
  exact (congrArg P (Subsingleton.elim (genericPoint (Spec (.of E))) x)).mp
    (genericStalk_zero E f geom dim F a q ann high)

include E f geom dim in
/-- Over a field of binary cohomological dimension at most d, the geometric
affine bound m gives vanishing of module cohomology above d+m. -/
theorem fourierArithmeticAffine_smallBound (d : ℕ) (base : FourierAnnihilatorBound (S) 2 d)
    (a n : ℕ) (ann : 2^a • 𝟙 F = 0) (high : d+m < n) : Subsingleton (Sheaf.H.{0} (underlyingAbelian F) n) := by
  let D := EtaleBaseChange.push f Λ
  let G (Z : Scheme.{0}) := (sheafSections Z.smallEtaleTopology (ModuleCat.{0} Λ)).obj (op (baseObject Z))
  have := EtaleNearbyCycles.pullback_finiteLimits (R := Λ) f
  have : D.PreservesInjectiveObjects := Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    ((etaleBaseChange f).sheafAdjunctionContinuous (ModuleCat.{0} Λ) (S).smallEtaleTopology Y.smallEtaleTopology)
  let e : (etaleBaseChange f).obj (baseObject (S)) ≅ baseObject Y :=
    MorphismProperty.Over.isoMk (asIso (pullback.snd (𝟙 (S)) f)) (Category.comp_id _)
  let cf : D ⋙ G (S) ≅ G Y := (sheafSections Y.smallEtaleTopology (ModuleCat.{0} Λ)).mapIso e.op.symm
  have zero : IsZero (((D ⋙ G (S)).rightDerived n).obj F) := by
    apply fourierCompositeCohomology_zero
    intro q hq
    by_cases low : q ≤ m
    · have : D.Additive := D.additive_of_preserves_binary_products
      have van := fourierModuleCohomology_zero_of_annihilator ((D.rightDerived q).obj F) (base.pow a)
        (coefficientAnnihilator_map (D.rightDerived q) ann) (q := n-q) (by omega)
      exact ModuleCat.isZero_iff_subsingleton.mpr (EndpointOrthogonality.geometricModuleDerivedSections _ (n-q)).addCommGroupIsoToAddEquiv.injective.subsingleton
    · have rel := fourierArithmeticAffine_relativeZero E f geom dim F a q ann (by omega)
      cases diff : n-q with
      | zero => exact ((G (S)).map_isZero rel).of_iso ((G (S)).rightDerivedZeroIsoSelf.app _)
      | succ m =>
        have := rel.injective
        exact (G (S)).isZero_rightDerived_obj_injective_succ _ _
  have z := zero.of_iso (((Functor.rightDerivedIsoOfNatIso cf n).app F).symm)
  have van := ModuleCat.isZero_iff_subsingleton.mp z
  exact (EndpointOrthogonality.geometricModuleDerivedSections F n).addCommGroupIsoToAddEquiv.symm.injective.subsingleton

/-- The unconditional geometric bound in dimension two. -/
theorem fourierGeometricAffineBound_two : FourierGeometricAffineBound 2 :=
  fun _ _ _ _ _ _ f _ dim a ↦ fourierAffineSurface_binaryPowerBound f dim a

section Surface
variable (dim₂ : topologicalKrullDim Y ≤ 2)

include E f dim₂ in
/-- All geometric direct-image terms above degree two vanish for an arithmetic affine surface. -/
theorem fourierArithmeticSurface_relativeZero (a q : ℕ) (ann : 2^a • 𝟙 F = 0) (high : 2 < q) :
    IsZero (((EtaleBaseChange.push f Λ).rightDerived q).obj F) :=
  fourierArithmeticAffine_relativeZero E f fourierGeometricAffineBound_two dim₂ F a q ann high

include E f dim₂ in
/-- An affine surface over a field of binary cohomological dimension at most d
has small module cohomology zero in all degrees above d+2. -/
theorem fourierArithmeticSurface_smallBound (d : ℕ) (base : FourierAnnihilatorBound (S) 2 d)
    (a n : ℕ) (ann : 2^a • 𝟙 F = 0) (high : d+2 < n) :
    Subsingleton (Sheaf.H.{0} (underlyingAbelian F) n) :=
  fourierArithmeticAffine_smallBound E f fourierGeometricAffineBound_two dim₂ F d base a n ann high

end Surface
end DimensionGrowth
