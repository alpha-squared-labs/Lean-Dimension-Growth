/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierThreeSpaceProjection
public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffineSupportedCohomology

/-! Ordinary cohomology of finite models of three-space from the nonclosed
third direct-image stalks on the parameter plane. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial Opposite
namespace DimensionGrowth
open EtaleCompactSections EtaleBaseChange EtaleNearbyCycles
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000

variable (k : Type) [Field k] [IsAlgClosed k] [NeZero (2 : k)] {R : Type} [CommRing R]
local notation "A" => MvPolynomial (Fin 2) k
local notation "V" => Spec (.of (Polynomial (MvPolynomial (Fin 2) k)))
local notation "S" => Spec (.of (MvPolynomial (Fin 2) k))
local notation "π" => Spec.map (CommRingCat.ofHom (Polynomial.C : (A) →+* Polynomial (A)))
local notation "b" => Spec.algebraMap k (A)
local notation "M" => ModuleCat.{0} R
local notation:max "sec" Y:arg => (sheafSections (Scheme.smallEtaleTopology Y) M).obj (op (baseObject Y))
variable {T : Scheme.{0}} (p : T ⟶ Spec (.of (Polynomial (MvPolynomial (Fin 2) k)))) [IsFinite p]
  (F : Sheaf T.smallEtaleTopology (ModuleCat.{0} R))


include k in
/-- All terms above total degree three vanish once the third image has zero
stalks at the nonclosed points of the plane. The second image is supported
on curves, since the generic strict fibre is an affine curve. -/
theorem fourierThreeSpace_finiteCohomology_of_nonclosedThird (a n : ℕ)
    (ann : 2^a • 𝟙 F = 0) (high : 3 < n)
    (third : ∀ x : (S), ¬ IsClosed ({x} : Set (S)) →
      IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj (((EtaleBaseChange.push (p ≫ (π)) R).rightDerived 3).obj F))) :
    Subsingleton (Sheaf.H.{0} (underlyingAbelian F) n) := by
  let f := p ≫ (π)
  let direct := EtaleBaseChange.push f R
  have : LocallyOfFiniteType (b) := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType k (A)))
  have := EtaleNearbyCycles.pullback_finiteLimits (R := R) f
  have : direct.PreservesInjectiveObjects := Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    ((etaleBaseChange f).sheafAdjunctionContinuous M (S).smallEtaleTopology T.smallEtaleTopology)
  let e : (etaleBaseChange f).obj (baseObject (S)) ≅ baseObject T :=
    MorphismProperty.Over.isoMk (asIso (pullback.snd (𝟙 (S)) f)) (Category.comp_id _)
  let cf : direct ⋙ (sec (S)) ≅ (sec T) := (sheafSections T.smallEtaleTopology M).mapIso e.op.symm
  have zero : IsZero (((direct ⋙ (sec (S))).rightDerived n).obj F) := by
    apply fourierCompositeCohomology_zero
    intro r hr
    by_cases highR : 3 < r
    · have van := fourierThreeSpace_finiteProjectionHigher_zero k p F a r ann highR
      cases eq : n-r with
      | zero => exact ((sec (S)).map_isZero van).of_iso ((sec (S)).rightDerivedZeroIsoSelf.app _)
      | succ u =>
        have := van.injective
        exact (sec (S)).isZero_rightDerived_obj_injective_succ _ _
    let G := (direct.rightDerived r).obj F
    have annG : 2^a • 𝟙 G = 0 := coefficientAnnihilator_map (direct.rightDerived r) ann
    suffices van : Subsingleton (Sheaf.H.{0} (underlyingAbelian G) (n-r)) from
      ModuleCat.isZero_iff_subsingleton.mpr (EndpointOrthogonality.geometricModuleDerivedSections G (n-r)).addCommGroupIsoToAddEquiv.injective.subsingleton
    by_cases low : r ≤ 1
    · exact fourierModuleCohomology_zero_of_annihilator G ((fourierAffinePlane_binaryBound k).pow a) annG (by omega)
    rcases (by omega : r = 2 ∨ r = 3) with rfl | rfl
    · apply fourierAffineSupported_curveBound (b) G a (n-2) annG _ (by omega)
      apply fourierAffineCoordinates_support_of_genericZero k 1 G
      exact fourierFiniteModel_genericStalk (b) p (geometricPoint (genericPoint (S))) (geometricPoint_image _) a 2 (by decide) F ann
    · exact fourierAffineSupported_pointBound (b) G (2^a) (n-3) annG (fourierSupport_of_nonclosedZero G third) (by omega)
  have z := zero.of_iso (((Functor.rightDerivedIsoOfNatIso cf n).app F).symm)
  have van := ModuleCat.isZero_iff_subsingleton.mp z
  exact (EndpointOrthogonality.geometricModuleDerivedSections F n).addCommGroupIsoToAddEquiv.symm.injective.subsingleton

local notation:max "C₂" Y:arg => (constantSheaf (Scheme.smallEtaleTopology Y) (ModuleCat.{0} (ZMod 2))).obj (ModuleCat.of (ZMod 2) (ZMod 2))

/-- The remaining ordinary three-dimensional test on finite surjective models:
the third direct image of the constant binary module has zero nonclosed stalks. -/
def FourierThreeSpaceNonclosedThird : Prop :=
  ∀ {Y : Scheme.{0}} (u : Y ⟶ (V)) [IsFinite u] [Surjective u], ∀ x : (S),
    ¬ IsClosed ({x} : Set (S)) → IsZero ((Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.obj
      (((push (u ≫ (π)) (ZMod 2)).rightDerived 3).obj (C₂ Y)))

/-- Stalk vanishing in degree three on the parameter plane implies vanishing
of the ordinary critical constant group of every finite model of three-space. -/
theorem fourierThreeSpace_constantCritical_of_nonclosedThird (third : FourierThreeSpaceNonclosedThird k) :
    FourierFiniteModelConstantCritical k 3 := by
  intro Y u _ _
  let i := Scheme.Spec.mapIso (MvPolynomial.finSuccEquiv k 2).toRingEquiv.toCommRingCatIso.symm.op
  let v := u ≫ i.hom
  have : IsFinite v := inferInstanceAs (IsFinite (u ≫ i.hom))
  have : Surjective v := inferInstanceAs (Surjective (u ≫ i.hom))
  have van := fourierThreeSpace_finiteCohomology_of_nonclosedThird k v (C₂ Y) 1 4
    (coefficientAnnihilator_of_ring _ (by simpa only [pow_one] using ZMod.natCast_self 2))
    (by decide) (third v)
  exact (fourierFiniteModel_constantCohomology Y 4).symm.injective.subsingleton

/-- The ordinary `Claim.fourierSupport` tests consist of the third stalks in dimension three
and the constant finite-model critical group in each dimension at least four. -/
theorem geometricRanks_fourierSupport_of_threeSpaceNonclosedThird (E : EtaleData)
    (ι : EllipticArtinSchreier.Coeff →+* ℂ)
    (fourier : Claim.perverseFourierInput (E.withGeometricRanks ι))
    (ordinary : ∀ (K : Type) [Field K] [Fintype K], ringChar K ≠ 2 →
      FourierThreeSpaceNonclosedThird (Alg K) ∧ ∀ e, FourierFiniteModelConstantCritical (Alg K) (e+4))
    (top : ∀ (K : Type) [Field K] [Fintype K], ringChar K ≠ 2 →
      ∀ e, FourierFiniteEtaleAffineBinaryBound (Alg K) (e+2)) :
    Claim.fourierSupport (E.withGeometricRanks ι) := by
  apply geometricRanks_fourierSupport_of_higherFiniteModels E ι fourier _ top
  intro K _ _ odd e
  obtain ⟨third, higher⟩ := ordinary K odd
  cases e with
  | zero =>
    have : NeZero (2 : Alg K) := ⟨by simpa only [map_ofNat] using
      (map_ne_zero (algebraMap K (Alg K))).mpr (Ring.two_ne_zero odd)⟩
    intro Y v _ _
    exact fourierThreeSpace_constantCritical_of_nonclosedThird (Alg K) third v
  | succ n => exact higher n

end DimensionGrowth
