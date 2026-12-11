/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierProjectiveLinePuncture
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityRelativeFiniteBoundary

-- The infinity-section description follows Stacks Project 59.95.6, Interlude I.

/-! The middle rows of Leray on the compactification are supported on the
section at infinity, which maps isomorphically to the base. This leaves
only the third proper direct image in the ordinary affine-plane calculation.
Stacks Project Lemma 59.92.2 (095U) supplies the proper bound mathematically. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
namespace DimensionGrowth
open EtaleCompactSections EtaleBaseChange
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable (k : Type) [Field k]
local notation "A" => Polynomial k
local notation "B" => Polynomial (Polynomial k)
local notation "D" => Localization.Away (Polynomial.X : A)
local notation "φ" => Polynomial.mapRingHom (Polynomial.C : k →+* A)
local notation "π" => Spec.map (CommRingCat.ofHom (φ))
local notation "π₁" => Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* B))
local notation "j₀" => Spec.algebraMap A D
local notation "xC" => projectiveLineXChart A
local notation "yC" => projectiveLineYChart A
local notation "P" => projectiveLine A
local notation "g" => (projectiveLine A ↘ Spec (CommRingCat.of (Polynomial k)))
local notation "e₀" => Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : A)))
local notation "s∞" => ((e₀) ≫ (yC))

theorem fourierInfinityChart_mem_open (y : Spec (CommRingCat.of (Polynomial (Polynomial k)))) :
    (yC) y ∈ Set.range (xC) ↔ (Polynomial.X : B) ∉ y.asIdeal := by
  obtain ⟨l,sq⟩ := fourierReciprocalChart_overlap k
  have eq : Set.range (pullback.snd (j₀) (π)) = (yC) ⁻¹' Set.range (xC) := by
    rw [← Scheme.Pullback.range_fst, ← sq.isoPullback_hom_fst,
      Scheme.Hom.comp_base,TopCat.coe_comp,sq.isoPullback.hom.surjective.range_comp]
  change y ∈ (yC) ⁻¹' Set.range (xC) ↔ _
  rw [← eq,Scheme.Pullback.range_snd]
  change (π) y ∈ Set.range (PrimeSpectrum.comap (algebraMap A D)) ↔ _
  rw [PrimeSpectrum.localization_away_comap_range D (X : A)]
  change (Polynomial.map C (X : A)) ∉ y.asIdeal ↔ _
  rw [map_X]

/-- The image of the infinity section is exactly the complement of the affine plane. -/
theorem fourierInfinitySection_range : Set.range (s∞) = (Set.range (xC))ᶜ := by
  ext z
  constructor
  · rintro ⟨u,rfl⟩
    rw [Scheme.Hom.comp_apply,Set.mem_compl_iff,fourierInfinityChart_mem_open,not_not]
    change (Polynomial.X : B) ∈ Ideal.comap (Polynomial.evalRingHom (0 : A)) u.asIdeal
    simp
  · intro hx
    obtain ⟨i,y,rfl⟩ := (projectiveLineGluingData A).ι_jointly_surjective z
    obtain ⟨i⟩ := i
    cases i with
    | false => exact False.elim (hx ⟨y,rfl⟩)
    | true =>
      have hy : (X : B) ∈ y.asIdeal := not_not.mp (fun h ↦ hx ((fourierInfinityChart_mem_open k y).mpr h))
      have mem : y ∈ Set.range (PrimeSpectrum.comap (Polynomial.evalRingHom (0 : A))) := by
        rw [range_comap_of_surjective _ _ fun a ↦ ⟨C a,by simp⟩]
        change RingHom.ker _ ≤ y.asIdeal
        rwa [Polynomial.ker_evalRingHom, map_zero, sub_zero, Ideal.span_singleton_le_iff_mem]
      obtain ⟨v,hv⟩ := mem
      exact ⟨v,congrArg (yC) hv⟩

theorem fourierInfinitySection_closed : IsClosedImmersion (s∞) := by
  have : IsClosedImmersion (e₀) := IsClosedImmersion.spec_of_surjective _ fun a ↦ ⟨C a,by simp⟩
  apply IsClosedImmersion.of_isPreimmersion
  rw [fourierInfinitySection_range]
  exact (xC).isOpenEmbedding.isOpen_range.isClosed_compl

@[reassoc] theorem fourierInfinitySection_projection : (s∞) ≫ (g) = 𝟙 _ := by
  rw [Category.assoc,projectiveLineYChart_comp_structureMorphism]
  change Spec.map _ ≫ Spec.map _ = _
  rw [← Spec.map_comp,← Spec.map_id]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (RingHom.ext fun x ↦ by simp)

variable {R : Type} [CommRing R]
local notation "M" => ModuleCat.{0} R
local notation "pf" f:arg => push f R

/-- Positive direct images under the open immersion have no positive higher image under the proper projection. -/
theorem fourierInfinitySection_higherAcyclic
    (F : Sheaf (Spec (CommRingCat.of (Polynomial (Polynomial k)))).smallEtaleTopology M) (r d : ℕ) :
    IsZero (((pf (g)).rightDerived (d+1)).obj (((pf (xC)).rightDerived (r+1)).obj F)) := by
  have := fourierInfinitySection_closed k
  have : IsFinite ((s∞) ≫ (g)) := by rw [fourierInfinitySection_projection]; infer_instance
  let G := ((pf (xC)).rightDerived (r+1)).obj F
  have outside (z : P) (hz : z ∉ Set.range (s∞)) : IsZero ((Scheme.pointSmallEtale (geometricPoint z)).sheafFiber.obj G) := by
    rw [fourierInfinitySection_range, Set.notMem_compl_iff] at hz
    obtain ⟨w,hw⟩ := hz
    obtain ⟨v,hv,_⟩ := Scheme.exists_fac_of_etale_of_isSepClosed (xC) (geometricPoint z) w (hw.trans (geometricPoint_image _).symm)
    rw [← hv]
    exact ((Scheme.pointSmallEtale v).sheafFiber.map_isZero (fourierOpen_selfHigher_zero (xC) F r)).of_iso
      ((arithmeticPullbackStalk (xC) M v).app G).symm
  have := closedSupport_unitIso (s∞) G outside
  let e := asIso ((smallEtaleModuleAdjunction (s∞) R).unit.app G)
  let H := (arithmeticPullback (s∞) M).obj G
  let c := (EndpointOrthogonality.finiteParameterHigherPush (p := (g)) (a := (s∞)) (q := (s∞) ≫ (g)) (s := 𝟙 _) R
    (Category.comp_id _).symm (d+1)).app H
  exact (((pf (𝟙 _)).map_isZero (finite_higherDirectImage_zero ((s∞) ≫ (g)) R H d)).of_iso c).of_iso
    (((pf (g)).rightDerived (d+1)).mapIso e)

variable [IsAlgClosed k] [NeZero (2 : k)]
/-- Degree three of the affine projection needs only degree three of the proper projection on j_*F. -/
theorem fourierPlane_third_of_properThird
    (F : Sheaf (Spec (CommRingCat.of (Polynomial (Polynomial k)))).smallEtaleTopology M)
    (a : ℕ) (ann : 2^a • 𝟙 F = 0) (properThird : IsZero (((pf (g)).rightDerived 3).obj ((pf (xC)).obj F))) :
    IsZero (((pf (π₁)).rightDerived 3).obj F) := by
  have := EtaleNearbyCycles.pullback_finiteLimits (R := R) (xC)
  have : (pf (xC)).PreservesInjectiveObjects := Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    ((etaleBaseChange (xC)).sheafAdjunctionContinuous M _ _)
  let e := EndpointOrthogonality.thickeningPushComp R (xC) (g) (π₁) (projectiveLineXChart_comp_structureMorphism A)
  suffices z : IsZero ((((pf (xC)) ⋙ (pf (g))).rightDerived 3).obj F) by
    exact z.of_iso ((Functor.rightDerivedIsoOfNatIso e 3).app F).symm
  apply fourierCompositeCohomology_zero
  intro r hr
  interval_cases r
  · exact properThird.of_iso (((pf (g)).rightDerived 3).mapIso ((pf (xC)).rightDerivedZeroIsoSelf.app F))
  · exact fourierInfinitySection_higherAcyclic k F 0 1
  · exact fourierInfinitySection_higherAcyclic k F 1 0
  · exact ((pf (g)).map_isZero (fourierProjectiveLine_openHigher_zero k F a 3 ann (by decide))).of_iso
      ((pf (g)).rightDerivedZeroIsoSelf.app _)

local notation "M₂" => ModuleCat.{0} (ZMod 2)

/-- The degree-three instance of proper relative cohomological dimension for the projective line (Stacks 095U). -/
def FourierProjectiveLineProperThird : Prop :=
  ∀ G : Sheaf (projectiveLine A).smallEtaleTopology M₂, IsZero (((push (g) (ZMod 2)).rightDerived 3).obj G)

/-- The single proper-image bound yields the closed strict-fibre test on every finite plane model. -/
theorem fourierPlane_closedStrictThird_of_proper (proper : FourierProjectiveLineProperThird k) : FourierPlaneClosedStrictThird k := by
  intro T f _ _ x _
  have : IsAffine T := isAffine_of_isAffineHom f
  let F := (constantSheaf T.smallEtaleTopology M₂).obj (ModuleCat.of (ZMod 2) (ZMod 2))
  let S := push f (ZMod 2)
  let H := push (π₁) (ZMod 2)
  let r := f ≫ (π₁)
  have := finite_push_exact f (ZMod 2)
  have : PreservesFiniteColimits S := Functor.preservesFiniteColimits_of_preservesHomology _
  have := EtaleNearbyCycles.pullback_finiteLimits (R := ZMod 2) f
  have : S.PreservesInjectiveObjects := Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    ((etaleBaseChange f).sheafAdjunctionContinuous M₂ _ _)
  let e := EndpointOrthogonality.thickeningPushComp (ZMod 2) f (π₁) r rfl
  let c := (Functor.rightDerivedIsoOfNatIso e 3).symm ≪≫ Stacks.Cohomology.CompositeRightDerived.compRightDerivedNatIso S H 3
  have ann : 2^1 • 𝟙 (S.obj F) = 0 := by simpa using coefficientAnnihilator_of_ring (S.obj F) (ZMod.natCast_self 2)
  have van := fourierPlane_third_of_properThird k (S.obj F) 1 ann (proper _)
  have stalk := (Scheme.pointSmallEtale (geometricPoint x)).sheafFiber.map_isZero (van.of_iso (c.app F))
  exact stalk.of_iso ((EtaleField.strictDirectImageCohomology (geometricPoint x) r 3).app F).symm

/-- The plane has binary cohomological dimension at most two conditional only on the specified proper degree-three vanishing. -/
theorem fourierAffinePlane_binaryBound_of_proper (proper : FourierProjectiveLineProperThird k) :
    FourierAnnihilatorBound (Spec (.of (MvPolynomial (Fin 2) k))) 2 2 :=
  fourierAffinePlane_binaryBound_of_closedStrictThird k (fourierPlane_closedStrictThird_of_proper k proper)

end DimensionGrowth
