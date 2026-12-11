/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierThreeSpaceNonclosedStalk

/-! Affine étale vanishing for every fixed binary-power exponent in every
dimension, by induction on the number of coordinates. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial Opposite
namespace DimensionGrowth
open EtaleCompactSections EtaleBaseChange EtaleNearbyCycles
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 80000

section Projection
variable (k : Type) [Field k] [IsAlgClosed k] [NeZero (2 : k)] (d : ℕ) {R : Type} [CommRing R]
local notation "A" => MvPolynomial (Fin d) k
local notation "V" => Spec (.of (Polynomial (MvPolynomial (Fin d) k)))
local notation "S" => Spec (.of (MvPolynomial (Fin d) k))
local notation "π" => Spec.map (CommRingCat.ofHom (Polynomial.C : (A) →+* Polynomial (A)))
local notation "b" => Spec.algebraMap k (A)
local notation "M" => ModuleCat.{0} R
local notation:max "sec" Y:arg => (sheafSections (Scheme.smallEtaleTopology Y) M).obj (op (baseObject Y))
variable {T : Scheme.{0}} (p : T ⟶ Spec (.of (Polynomial (MvPolynomial (Fin d) k)))) [IsFinite p]
  (F : Sheaf T.smallEtaleTopology (ModuleCat.{0} R))


omit [IsAlgClosed k] [NeZero (2 : k)] in
private theorem coordinateDimension : topologicalKrullDim (S) ≤ d := by
  change topologicalKrullDim (PrimeSpectrum (A)) ≤ d
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field, zero_add, Nat.card_eq_fintype_card, Fintype.card_fin]

private theorem spaceBound (geom : FourierGeometricAffineBound d) :
    FourierAnnihilatorBound (S) 2 d := by
  have : LocallyOfFiniteType (b) := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType k (A)))
  simpa only [pow_one] using geom k (b) (coordinateDimension k d) 1

include k p in
/-- For a finite model over affine (d+1)-space the Leray terms of the coordinate
projection vanish above total degree d+1 under the geometric bounds through d. -/
theorem fourierAffineCoordinates_finiteCohomology (geom : ∀ i, i ≤ d → FourierGeometricAffineBound i)
    (pos : 0 < d) (a n : ℕ) (ann : 2^a • 𝟙 F = 0) (high : d+1 < n) :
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
    by_cases highR : d+1 < r
    · have van := fourierAffineCoordinates_finiteProjectionHigher_zero k d (fun i _ h ↦ geom i h) pos p F a r ann highR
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
    · exact fourierModuleCohomology_zero_of_annihilator G ((spaceBound k d (geom d le_rfl)).pow a) annG (by omega)
    let u := d+1-r
    apply fourierAffineSupported_moduleBound (b) G (2^a) u u (n-r) annG _ (by dsimp [u]; omega)
      (fun g _ h ↦ geom u (by dsimp [u]; omega) k g h a)
    intro x nonzero
    rcases fourierPoint_dimensionOrTrdeg k (A) x u with small | large
    · exact ⟨u,small,le_rfl⟩
    · exact False.elim (nonzero (fourierAffineCoordinates_finiteProjectionStalk k d (r-2) (u+1)
        (geom _ (by omega)) (by dsimp [u]; omega) p x large F a r ann (by omega)))
  have z := zero.of_iso (((Functor.rightDerivedIsoOfNatIso cf n).app F).symm)
  have van := ModuleCat.isZero_iff_subsingleton.mp z
  exact (EndpointOrthogonality.geometricModuleDerivedSections F n).addCommGroupIsoToAddEquiv.symm.injective.subsingleton

local notation:max "C₂" Y:arg => (constantSheaf (Scheme.smallEtaleTopology Y) (ModuleCat.{0} (ZMod 2))).obj (ModuleCat.of (ZMod 2) (ZMod 2))

/-- The ordinary critical group with constant binary coefficients on finite
surjective models in the new dimension. -/
theorem fourierAffineCoordinates_constantCritical (geom : ∀ i, i ≤ d → FourierGeometricAffineBound i)
    (pos : 0 < d) : FourierFiniteModelConstantCritical k (d+1) := by
  intro Y u _ _
  let i := Scheme.Spec.mapIso (MvPolynomial.finSuccEquiv k d).toRingEquiv.toCommRingCatIso.symm.op
  let v := u ≫ i.hom
  have : IsFinite v := inferInstanceAs (IsFinite (u ≫ i.hom))
  have van := fourierAffineCoordinates_finiteCohomology k d v (C₂ Y) geom pos 1 (d+2)
    (coefficientAnnihilator_of_ring _ (by simpa only [pow_one] using ZMod.natCast_self 2)) (by omega)
  exact (fourierFiniteModel_constantCohomology Y (d+2)).symm.injective.subsingleton

private theorem succSpace_bound (geom : ∀ i, i ≤ d → FourierGeometricAffineBound i) (pos : 0 < d) :
    FourierAnnihilatorBound (Spec (.of (MvPolynomial (Fin (d+1)) k))) 2 (d+1) :=
  (fourierAffineBinaryBound_iff_finiteModelConstant k d (spaceBound k d (geom d le_rfl))).2
    (fourierAffineCoordinates_constantCritical k d geom pos)

end Projection

/-- Over any separably closed field of characteristic different from two,
every finite type affine scheme of dimension at most n has étale cohomology
zero above n for arbitrary abelian sheaves annihilated by a fixed power of two. -/
theorem fourierGeometricAffineVanishing (n : ℕ) : FourierGeometricAffineBound n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      intro K _ _ _ Y _ f _ dim a F _ q high
      have : IsFinite f := isFinite_of_finiteType_of_topologicalKrullDim_le_zero K f (by simpa using dim)
      cases q with
      | zero => omega
      | succ q => exact fourierClosedFinite_positive f F q
    | succ d =>
      by_cases pos : 0 < d
      · intro K _ _ _ Y _ p _ dim a
        let L := AlgebraicClosure K
        let g := Spec.map (CommRingCat.ofHom (algebraMap K L))
        have : UniversalHomeomorphism (pullback.fst p g) :=
          ⟨MorphismProperty.pullback_fst p g (universalHomeomorphism_specMap_algebraMap K L).universally_isHomeomorph⟩
        have : NeZero (2 : L) := ⟨by simpa only [map_ofNat] using (map_ne_zero (algebraMap K L)).mpr (NeZero.ne (2 : K))⟩
        have : IsAffineHom p := inferInstance
        have : IsAffine (pullback p g) := isAffine_of_isAffineHom (pullback.snd p g)
        have eq := IsHomeomorph.topologicalKrullDim_eq _ (isHomeomorph_pullbackFst_specMap_algebraMap K L p)
        apply FourierAnnihilatorBound.of_universalHomeomorphism (pullback.fst p g)
        exact fourierAffineAnnihilatorBound_of_oneSpace (2^a) (d+1)
          ((succSpace_bound L d (fun i le ↦ ih i (by omega)) pos).pow a) (pullback.snd p g) (eq.le.trans dim)
      · obtain rfl : d = 0 := by omega
        exact fun _ _ _ _ _ _ p _ dim a ↦ fourierSeparableAffineCurve_binaryPowerBound p dim a

/-- The standard affine-space input for excision with binary coefficients. -/
theorem fourierGeometricAffineSpace_binaryBound (k : Type) [Field k] [IsAlgClosed k] [NeZero (2 : k)]
    (d : ℕ) : FourierAnnihilatorBound (Spec (.of (MvPolynomial (Fin d) k))) 2 d :=
  spaceBound k d (fourierGeometricAffineVanishing d)

/-- The ordinary qcqs bound for binary-power coefficients over a separably closed field. -/
theorem fourierGeometricQcqsVanishing (n : ℕ) {K : Type} [Field K] [IsSepClosed K] [NeZero (2 : K)]
    {Y : Scheme.{0}} [CompactSpace Y] [QuasiSeparatedSpace Y] (p : Y ⟶ Spec (.of K))
    [LocallyOfFiniteType p] (dim : topologicalKrullDim Y ≤ n) (a : ℕ) : FourierAnnihilatorBound Y (2^a) (n+n) := by
  apply FourierAnnihilatorBound.of_affineOpens (2^a) n n dim
  intro U aff
  have : IsAffine U.toScheme := aff
  exact fourierGeometricAffineVanishing n K (U.ι ≫ p) (U.ι.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans dim) a

/-- On a proper compactification of dimension at most n the compact
cohomology of every abelian sheaf of fixed binary-power exponent vanishes
strictly above degree 2n. -/
theorem fourierGeometricCompactVanishing (n : ℕ) {K : Type} [Field K] [IsSepClosed K] [NeZero (2 : K)]
    {Y U : Scheme.{0}} (p : Y ⟶ Spec (.of K)) [IsProper p] (dim : topologicalKrullDim Y ≤ n)
    (j : U ⟶ Y) [IsOpenImmersion j] (F : Sheaf U.smallEtaleTopology AddCommGrpCat.{1})
    (a q : ℕ) (ann : 2^a • 𝟙 F = 0) (high : 2*n < q) :
    Subsingleton (Sheaf.H.{1} ((Stacks.EtaleCohomology.extensionByZero.{0,0} j).obj F) q) := by
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace p
  have : IsNoetherian Y := { __ := LocallyOfFiniteType.isLocallyNoetherian p }
  let J := Stacks.EtaleCohomology.extensionByZero.{0,0} j
  have : J.Additive := inferInstanceAs (Stacks.EtaleCohomology.extensionByZero.{0,0} j).Additive
  exact fourierGeometricQcqsVanishing n p dim a (J.obj F) (coefficientAnnihilator_map J ann) q (by omega)

/-- Over a field of binary cohomological dimension at most c, a finite type
affine scheme of dimension at most n has fixed binary-power cohomology
zero above c+n. -/
theorem fourierArithmeticAffineVanishing (K : Type) [Field K] [NeZero (2 : K)] (n c : ℕ)
    (base : FourierAnnihilatorBound (Spec (.of K)) 2 c)
    {Y : Scheme.{0}} [IsAffine Y] (p : Y ⟶ Spec (.of K)) [LocallyOfFiniteType p]
    (dim : topologicalKrullDim Y ≤ n) (a : ℕ) : FourierAnnihilatorBound Y (2^a) (c+n) :=
  fourierArithmeticAffine_binaryPowerBound K n c base (fun i _ _ ↦ fourierGeometricAffineVanishing i) p dim a

/-- For `Claim.fourierSupport` only the compact top-degree bound on integral finite étale
charts in dimension at least two is still needed after the Fourier input. -/
theorem geometricRanks_fourierSupport_of_compactTop (E : EtaleData)
    (ι : EllipticArtinSchreier.Coeff →+* ℂ)
    (fourier : Claim.perverseFourierInput (E.withGeometricRanks ι))
    (top : ∀ (K : Type) [Field K] [Fintype K], ringChar K ≠ 2 →
      ∀ e, FourierFiniteEtaleAffineBinaryBound (Alg K) (e+2)) :
    Claim.fourierSupport (E.withGeometricRanks ι) := by
  apply geometricRanks_fourierSupport_of_fourDimensionalFiniteModels E ι fourier _ top
  intro K _ _ odd e T p _ _
  have : NeZero (2 : Alg K) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap K (Alg K))).mpr (Ring.two_ne_zero odd)⟩
  exact (spaceBound (Alg K) (e+4) (fourierGeometricAffineVanishing _)).finite p _
    (finiteModelConstant_annihilator T) _ (by omega)

end DimensionGrowth
