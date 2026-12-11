/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleAffineCharacter
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructiblePrincipalCompact
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleUnitProjection

/-! Degreewise identification of the compact module on a principal open and
the arithmetic character space of the simultaneous root cover on its localization. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open BettiPhaseGraph ConstructiblePhaseModel EndpointOrthogonality EllipticArtinSchreier EtaleCompactSections
open ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem specAlgebraMapTower (K A B : Type) [Field K] [CommRing A] [CommRing B]
    [Algebra K A] [Algebra A B] [Algebra K B] [IsScalarTower K A B] :
    Spec.algebraMap A B ≫ Spec.algebraMap K A = Spec.algebraMap K B := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ (IsScalarTower.algebraMap_apply K A B a).symm))

private theorem finiteTypeSpecNoetherian (K R : Type) [Field K] [CommRing R] [Algebra K R] [Algebra.FiniteType K R] :
    IsNoetherian (Spec (.of R)) := by
  have : LocallyOfFiniteType (Spec.algebraMap K R) := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)
  exact { __ := LocallyOfFiniteType.isLocallyNoetherian (Spec.algebraMap K R) }

variable {k : Type} [Field k] [Fintype k] {n : ℕ} {S : Set (Vec (Alg k) n)} {v u : Vec (Alg k) n → Alg k}
    (M : ConstructiblePhaseModel (k := k) S v) (U : ConstructiblePhaseModel (k := k) S u)
    (g : Poly (Alg k) n)
    (principal : ∀ z : zeroLocus (Alg k) (vanishingIdeal (Alg k) S), z.val ∈ S ↔ eval z.val g ≠ 0)
    (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
local notation "Ω" => Alg k
local notation "A" => fourierComponentRing S
local notation "g₀" => Ideal.Quotient.mk (vanishingIdeal Ω S) g
local notation "R" => Localization.Away (g₀)
local notation "φ" => algebraMap (A) (R)
local notation "base" T:arg => ((algebraMap (Alg k) T).comp (algebraMap k (Alg k))).toAlgebra
local notation "Kχ" => ↥(characterCoefficientField ι ψ)

include principal in
/-- One compactification of the affine principal open computes every degree
of the common geometric additive module as a deck-character space. -/
theorem principalAdditiveCharacterRanks (one : ∀ x ∈ S, u x = 1) :
    let := base (R)
    ∃ J : CompactificationOf (Over.mk (Spec.algebraMap Ω (R))), ∀ i : ℕ,
      Module.finrank Coeff (M.compactModule odd ι ψ i) =
      Module.finrank (Kχ) (arithmeticCharacterFieldSpace ι ψ ((φ) M.phase) ((φ) U.phase) J (i : ℤ)) := by
  let := base (A)
  let := base (R)
  let := phaseCoordinateRing_nontrivial M
  let := M.principalChart_nontrivial g principal
  let : Algebra.FiniteType Ω (R) := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  let := finiteTypeSpecNoetherian Ω (R)
  let C := fourierConstructibleCompactification (vanishingIdeal Ω S) M.interiorOpen
  let e := M.principalInteriorIso g principal
  have hbase : e.hom ≫ M.interiorOpen.ι ≫ Spec.algebraMap Ω (A) = Spec.algebraMap Ω (R) := by
    rw [← Category.assoc,M.principalInteriorIso_fac,specAlgebraMapTower]
  let C' := C.precomp e.hom hbase
  have compatible (c : k) : (φ) (algebraMap k (A) c) = algebraMap k (R) c :=
    (IsScalarTower.algebraMap_apply Ω (A) (R) (algebraMap k Ω c)).symm
  have hu : (φ) U.phase = 1 := (congrArg (φ) (phase_eq_one_of_constant U one)).trans (map_one _)
  have two : IsUnit (2 : Ω) := (geometricTwo_neZero odd).out.isUnit
  have twoR : IsUnit (2 : R) := by simpa only [map_ofNat] using two.map (algebraMap Ω (R))
  let comp := phaseCoordinatePullback (φ) compatible M.phase ((φ) M.phase) rfl
  refine ⟨stacksCompactification C',fun i ↦ ?_⟩
  exact (M.principalAdditiveCompactIso g principal C odd ι ψ i).toLinearEquiv.finrank_eq.trans
    ((compactTowerRank_congr C'.j comp ι ψ i).trans
      (affineAdditiveRank_eq_arithmeticCharacterSpace ((φ) M.phase) ((φ) U.phase) (hu ▸ isUnit_one) twoR odd
        ι ψ C' i two hu))

local notation "B" => U.unitChart
local notation "loc" => algebraMap (A) (B)
local notation "Λ" => Integral k

include principal in
/-- On a principal open with arbitrary nonvanishing unit, the degreewise
signed module uses the same coordinate algebra as the untwisted phase. -/
theorem principalSignedCharacterRanks (nz : ∀ x ∈ S, u x ≠ 0) :
    letI := base (R)
    ∃ J : CompactificationOf (Over.mk (Spec.algebraMap Ω (R))), ∀ i : ℕ,
      Module.finrank Coeff (M.signCompactModule U nz odd ι ψ i) =
      Module.finrank (Kχ) (arithmeticCharacterFieldSpace ι ψ ((φ) M.phase) ((φ) U.phase) J (i : ℤ)) := by
  let := base (B)
  let := base (R)
  let := U.unitChart_nontrivial nz
  let := U.principalChart_nontrivial g principal
  let : Algebra.FiniteType Ω (R) := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  let := finiteTypeSpecNoetherian Ω (R)
  let ρ := U.unitToPrincipal g principal nz
  let w := Spec.map (CommRingCat.ofHom ρ)
  let e := U.principalToUnitInterior g principal nz
  have commutesBase (c : Ω) : ρ (algebraMap Ω (B) c) = algebraMap Ω (R) c := by
    rw [IsScalarTower.algebraMap_apply Ω (A) (B),U.unitToPrincipal_apply,← IsScalarTower.algebraMap_apply Ω (A) (R)]
  have structureMap : w ≫ Spec.algebraMap Ω (B) = Spec.algebraMap Ω (R) := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext commutesBase))
  have hbase : e.hom ≫ U.unitChartInterior.ι ≫ Spec.algebraMap Ω (B) = Spec.algebraMap Ω (R) := by
    rw [← Category.assoc,U.principalToUnitInterior_fac]
    exact structureMap
  let J₀ := U.unitCompactification odd
  let C := TauCeti.Compactification.ofHom (U.unitChartInterior.ι ≫ J₀.j) J₀.p (by rw [Category.assoc,J₀.obj.ι_π])
  let C' := C.precomp e.hom hbase
  have unit : IsUnit ((φ) U.phase) := U.principalChart_phaseUnit g principal nz
  have two : IsUnit (2 : R) := by
    simpa only [map_ofNat] using (geometricTwo_neZero odd).out.isUnit.map (algebraMap Ω (R))
  let et := (KummerSign.cover_finiteEtale ((φ) U.phase) unit two).1
  let D := signedTower (k := k) (loc M.phase) (loc U.phase) (U.unitChartEtale odd nz)
  let tower := signedTower_baseChange (k := k) ρ (fun c ↦ commutesBase (algebraMap k Ω c))
    (loc M.phase) (loc U.phase) ((φ) M.phase) ((φ) U.phase)
    (U.unitToPrincipal_apply g principal nz _) (U.unitToPrincipal_apply g principal nz _) (U.unitChartEtale odd nz) et
  have op : IsOpen U.unitChartLocus := (U.unitChartLocus_eq_basicOpen_of_principal g principal) ▸
    (PrimeSpectrum.basicOpen (loc (g₀))).isOpen
  refine ⟨stacksCompactification C',fun i ↦ ?_⟩
  let coords := Functor.isoWhiskerRight (arithmeticPullbackOpenRestriction (ModuleCat.{0} (Λ)) U.unitChartInterior.ι).symm
    (fourierCompactModuleFunctor C.j (Λ) i) ≪≫
    compactOpenCoordinates e U.unitChartInterior.ι w (U.principalToUnitInterior_fac g principal nz) C.j (Λ) i
  let spec := (ModuleCat.extendScalars (specialize k ι ψ)).mapIso (lim.mapIso (Functor.isoWhiskerLeft D coords))
  exact (M.signCompactOpenModel U nz odd op C ι ψ i ≪≫ spec).toLinearEquiv.finrank_eq.trans
    ((compactTowerRank_congr C'.j tower ι ψ i).trans
      (affineSignedRank_eq_arithmeticCharacterSpace ((φ) M.phase) ((φ) U.phase) unit two odd ι ψ C' i))

end DimensionGrowth.Deligne
