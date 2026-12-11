/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffineSpaceReciprocalChart
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierRelativeLineCohomology

/-! Higher direct images of the projection from affine three-space to the plane. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
namespace DimensionGrowth
open EtaleCompactSections EtaleBaseChange
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Infinity
variable (A : Type) [CommRing A] {R : Type} [CommRing R]
local notation "M" => ModuleCat.{0} R
local notation "X₁" => projectiveLineXChart A
local notation "g" => (projectiveLine A ↘ Spec (.of A))
local notation "i∞" => projectiveLineInfinitySection A
local notation "pf" f:arg => push f R

/-- Positive open direct images live on the infinity section, which has no
higher direct images over the base. This holds over every affine base. -/
theorem fourierRelativeLine_infinityAcyclic (F : Sheaf (Spec (.of A[X])).smallEtaleTopology M) (r d : ℕ) :
    IsZero (((pf (g)).rightDerived (d+1)).obj (((pf (X₁)).rightDerived (r+1)).obj F)) := by
  have : IsFinite ((i∞) ≫ (g)) := by rw [projectiveLineInfinitySection_comp_structureMorphism]; infer_instance
  let G := ((pf (X₁)).rightDerived (r+1)).obj F
  have outside (z : projectiveLine A) (hz : z ∉ Set.range (i∞)) :
      IsZero ((Scheme.pointSmallEtale (geometricPoint z)).sheafFiber.obj G) := by
    rw [range_projectiveLineInfinitySection, Set.notMem_compl_iff] at hz
    obtain ⟨w,hw⟩ := hz
    obtain ⟨v,hv,_⟩ := Scheme.exists_fac_of_etale_of_isSepClosed (X₁) (geometricPoint z) w (hw.trans (geometricPoint_image _).symm)
    rw [← hv]
    exact ((Scheme.pointSmallEtale v).sheafFiber.map_isZero (fourierOpen_selfHigher_zero (X₁) F r)).of_iso
      ((arithmeticPullbackStalk (X₁) M v).app G).symm
  have := closedSupport_unitIso (i∞) G outside
  let e := asIso ((smallEtaleModuleAdjunction (i∞) R).unit.app G)
  let H := (arithmeticPullback (i∞) M).obj G
  let c := (EndpointOrthogonality.finiteParameterHigherPush (p := (g)) (a := (i∞)) (q := (i∞) ≫ (g)) (s := 𝟙 _) R
    (Category.comp_id _).symm (d+1)).app H
  exact (((pf (𝟙 _)).map_isZero (finite_higherDirectImage_zero ((i∞) ≫ (g)) R H d)).of_iso c).of_iso
    (((pf (g)).rightDerived (d+1)).mapIso e)
end Infinity

section Coordinates
variable (k : Type) [Field k] [IsAlgClosed k] [NeZero (2 : k)] (d : ℕ) (geom : ∀ i, 0 < i → i ≤ d → FourierGeometricAffineBound i) (positive : 0 < d) {R Ω : Type} [CommRing R] [Field Ω] [IsSepClosed Ω]
local notation "A" => MvPolynomial (Fin d) k
local notation "B" => Polynomial (MvPolynomial (Fin d) k)
local notation "V" => Spec (.of (B))
local notation "P" => projectiveLine (A)
local notation "g" => (projectiveLine (A) ↘ Spec (.of (A)))
local notation "xC" => projectiveLineXChart (A)
local notation "yC" => projectiveLineYChart (A)
local notation "π" => Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (MvPolynomial.C : k →+* (A))))
local notation "π₁" => Spec.map (CommRingCat.ofHom (Polynomial.C : (A) →+* (B)))
local notation "M" => ModuleCat.{0} R
local notation "pf" f:arg => push f R

include geom in
/-- The actual stalk of the direct image from the affine chart vanishes above
degree d+1 at every geometric point of the infinity section over affine d-space. -/
theorem fourierAffineCoordinates_infinityStalk (t : Spec (.of Ω) ⟶ (V)) (zero : Polynomial.X ∈ (t default).asIdeal)
    (F : Sheaf (V).smallEtaleTopology M) (a q : ℕ) (ann : 2^a • 𝟙 F = 0) (high : d+1 < q) :
    IsZero ((Scheme.pointSmallEtale (t ≫ (yC))).sheafFiber.obj (((pf (xC)).rightDerived q).obj F)) := by
  obtain ⟨u,sq⟩ := fourierAffineCoordinates_projectiveOverlap k d
  have := fourierAffineCoordinates_reciprocalFiniteType k d
  have dim : topologicalKrullDim (pullback (Spec.algebraMap (Polynomial k) (RatFunc k)) (π) : Scheme.{0}) ≤ (d : ℕ) := by
    rw [(Scheme.homeoOfIso (fourierAffineCoordinates_reciprocalGenericFibre k d)).isHomeomorph.topologicalKrullDim_eq]
    change topologicalKrullDim (PrimeSpectrum (MvPolynomial (Fin d) (RatFunc k))) ≤ (d : ℕ)
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field,zero_add,Nat.card_eq_fintype_card,Fintype.card_fin]
  let U := arithmeticPullback u M
  let G := ((pf (xC)).rightDerived q).obj F
  let stalk := (Scheme.pointSmallEtale t).sheafFiber («A» := M)
  have center : Polynomial.X ∈ ((t ≫ (π)) default).asIdeal := by
    change Polynomial.map _ Polynomial.X ∈ (t default).asIdeal
    simpa only [map_X] using zero
  have : NeZero (2 : RatFunc k) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (RatFunc k))).mpr (NeZero.ne (2 : k))⟩
  have h := fourierPuncture_boundaryStalk_of_affineBound (π) t d (d+1) dim center (U.obj F) a q (coefficientAnnihilator_map U ann) high
    (fun f _ h ↦ by simpa only [Nat.add_comm 1 d] using fourierArithmeticAffine_binaryPowerBound (RatFunc k) d 1 (fourierFunctionField_binaryBound k (RatFunc k)) geom f h a)
  exact (h.of_iso (stalk.mapIso ((EndpointOrthogonality.etaleParameterHigherIso sq R q).app F))).of_iso
    ((arithmeticPullbackStalk (yC) M t).app G).symm

include geom in
/-- Above degree d+1 the direct image under the original open immersion of
affine (d+1)-space in the projective line over affine d-space vanishes. -/
theorem fourierAffineCoordinates_openHigher_zero (F : Sheaf (V).smallEtaleTopology M) (a q : ℕ)
    (ann : 2^a • 𝟙 F = 0) (high : d+1 < q) : IsZero (((pf (xC)).rightDerived q).obj F) := by
  let G := ((pf (xC)).rightDerived q).obj F
  apply EtaleLinearHom.geometricStalks_conservative.isZero_iff.mpr
  intro z
  let ξ := geometricPoint (S := (P)) z
  change IsZero ((Scheme.pointSmallEtale ξ).sheafFiber.obj G)
  by_cases onOpen : z ∈ Set.range (xC)
  · obtain ⟨w,hw⟩ := onOpen
    obtain ⟨v,hv,_⟩ := Scheme.exists_fac_of_etale_of_isSepClosed (xC) ξ w (hw.trans (geometricPoint_image _).symm)
    rw [← hv]
    have van : IsZero ((arithmeticPullback (xC) M).obj G) := by
      cases q with
      | zero => omega
      | succ n => exact fourierOpen_selfHigher_zero (xC) F n
    exact ((Scheme.pointSmallEtale v).sheafFiber.map_isZero van).of_iso ((arithmeticPullbackStalk (xC) M v).app G).symm
  · obtain ⟨i,w,hw⟩ := (projectiveLineGluingData (A)).ι_jointly_surjective z
    obtain ⟨i⟩ := i
    cases i with
    | false => exact False.elim (onOpen ⟨w,hw⟩)
    | true =>
      change (yC) w = z at hw
      obtain ⟨v,hv,hpoint⟩ := Scheme.exists_fac_of_etale_of_isSepClosed (yC) ξ w (hw.trans (geometricPoint_image _).symm)
      rw [← hv]
      apply fourierAffineCoordinates_infinityStalk k d geom v _ F a q ann high
      by_contra h
      apply onOpen
      rw [← hw, ← hpoint]
      exact (projectiveLineYChart_mem_range_xChart_iff (A) _).mpr h

include geom positive in
/-- The affine projection to affine d-space has zero higher direct
images above d+1 on every small module sheaf annihilated by a power of two. -/
theorem fourierAffineCoordinates_projectionHigher_zero (F : Sheaf (V).smallEtaleTopology M) (a q : ℕ)
    (ann : 2^a • 𝟙 F = 0) (high : d+1 < q) : IsZero (((pf (π₁)).rightDerived q).obj F) := by
  have := EtaleNearbyCycles.pullback_finiteLimits (R := R) (xC)
  have : (pf (xC)).PreservesInjectiveObjects := Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    ((etaleBaseChange (xC)).sheafAdjunctionContinuous M _ _)
  let e := EndpointOrthogonality.thickeningPushComp R (xC) (g) (π₁) (projectiveLineXChart_comp_structureMorphism (A))
  suffices z : IsZero ((((pf (xC)) ⋙ (pf (g))).rightDerived q).obj F) by
    exact z.of_iso ((Functor.rightDerivedIsoOfNatIso e q).app F).symm
  apply fourierCompositeCohomology_zero
  intro r hr
  cases r with
  | zero =>
    have two : IsUnit (2 : (A)) := by simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (NeZero.ne (2 : k))).map (algebraMap k (A))
    have ann' := coefficientAnnihilator_map (pf (xC)) ann
    have v := fourierRelativeLine_higherDirectImage (A) (𝟙 (P)) two ((pf (xC)).obj F) a ann' q (by omega)
    rw [Category.id_comp] at v
    simpa only [Nat.sub_zero] using v.of_iso (((pf (g)).rightDerived q).mapIso ((pf (xC)).rightDerivedZeroIsoSelf.app F))
  | succ r =>
    cases eq : q-(r+1) with
    | zero =>
      have v := fourierAffineCoordinates_openHigher_zero k d geom F a (r+1) ann (by omega)
      exact ((pf (g)).map_isZero v).of_iso ((pf (g)).rightDerivedZeroIsoSelf.app _)
    | succ d => exact fourierRelativeLine_infinityAcyclic (A) F r d

include geom positive in
/-- The same bound applies before a finite morphism to the affine chart. -/
theorem fourierAffineCoordinates_finiteProjectionHigher_zero {T : Scheme.{0}} (p : T ⟶ (V)) [IsFinite p]
    (F : Sheaf T.smallEtaleTopology M) (a q : ℕ) (ann : 2^a • 𝟙 F = 0) (high : d+1 < q) :
    IsZero (((pf (p ≫ (π₁))).rightDerived q).obj F) := by
  let c := (EndpointOrthogonality.finiteParameterHigherPush (p := (π₁)) (a := p) (q := p ≫ (π₁)) (s := 𝟙 _)
    R (Category.comp_id _).symm q).app F
  have v := fourierAffineCoordinates_projectionHigher_zero k d geom positive ((pf p).obj F) a q (coefficientAnnihilator_map (pf p) ann) high
  exact (v.of_iso c.symm).of_iso ((Functor.sheafPushforwardContinuousId' (EndpointOrthogonality.thickeningSiteId _) M _).app _).symm

end Coordinates


variable (k : Type) [Field k] [IsAlgClosed k] [NeZero (2 : k)] {R Ω : Type} [CommRing R] [Field Ω] [IsSepClosed Ω]
local notation "A" => MvPolynomial (Fin 2) k
local notation "B" => Polynomial (MvPolynomial (Fin 2) k)
local notation "V" => Spec (.of (B))
local notation "P" => projectiveLine (A)
local notation "g" => (projectiveLine (A) ↘ Spec (.of (A)))
local notation "xC" => projectiveLineXChart (A)
local notation "yC" => projectiveLineYChart (A)
local notation "π" => Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (MvPolynomial.C : k →+* (A))))
local notation "π₁" => Spec.map (CommRingCat.ofHom (Polynomial.C : (A) →+* (B)))
local notation "M" => ModuleCat.{0} R
local notation "pf" f:arg => push f R

private theorem geometric_through_two (i : ℕ) (pos : 0 < i) (le : i ≤ 2) : FourierGeometricAffineBound i := by
  rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
  · exact fun _ _ _ _ _ _ f _ dim a ↦ fourierSeparableAffineCurve_binaryPowerBound f dim a
  · exact fourierGeometricAffineBound_two

/-- The actual stalk of the direct image from the affine chart vanishes above
degree three at every geometric point of the infinity section over the plane. -/
theorem fourierThreeSpace_infinityStalk (t : Spec (.of Ω) ⟶ (V)) (zero : Polynomial.X ∈ (t default).asIdeal)
    (F : Sheaf (V).smallEtaleTopology M) (a q : ℕ) (ann : 2^a • 𝟙 F = 0) (high : 3 < q) :
    IsZero ((Scheme.pointSmallEtale (t ≫ (yC))).sheafFiber.obj (((pf (xC)).rightDerived q).obj F)) :=
  fourierAffineCoordinates_infinityStalk k 2 geometric_through_two t zero F a q ann high

/-- Above degree three the direct image under the original open immersion of
affine three-space in the projective line over the plane vanishes. -/
theorem fourierThreeSpace_openHigher_zero (F : Sheaf (V).smallEtaleTopology M) (a q : ℕ)
    (ann : 2^a • 𝟙 F = 0) (high : 3 < q) : IsZero (((pf (xC)).rightDerived q).obj F) :=
  fourierAffineCoordinates_openHigher_zero k 2 geometric_through_two F a q ann high

/-- The affine projection to the parameter plane has zero higher direct
images above three on every small module sheaf annihilated by a power of two. -/
theorem fourierThreeSpace_projectionHigher_zero (F : Sheaf (V).smallEtaleTopology M) (a q : ℕ)
    (ann : 2^a • 𝟙 F = 0) (high : 3 < q) : IsZero (((pf (π₁)).rightDerived q).obj F) :=
  fourierAffineCoordinates_projectionHigher_zero k 2 geometric_through_two (by decide) F a q ann high

/-- The same bound applies before a finite morphism to the affine chart. -/
theorem fourierThreeSpace_finiteProjectionHigher_zero {T : Scheme.{0}} (p : T ⟶ (V)) [IsFinite p]
    (F : Sheaf T.smallEtaleTopology M) (a q : ℕ) (ann : 2^a • 𝟙 F = 0) (high : 3 < q) :
    IsZero (((pf (p ≫ (π₁))).rightDerived q).obj F) :=
  fourierAffineCoordinates_finiteProjectionHigher_zero k 2 geometric_through_two (by decide) p F a q ann high

end DimensionGrowth
