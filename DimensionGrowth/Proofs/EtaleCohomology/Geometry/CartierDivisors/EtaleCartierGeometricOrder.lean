/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.CartierDivisors.EtaleCartierAffineGeneric
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.CartierDivisors.EtaleCartierPicardOrder

/-! Cartier multiplicities at nongeneric geometric points of an affine
integral scheme. Pointed étale localization identifies the generic
function germs with the fraction field when the geometric local ring is a DVR. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped nonZeroDivisors

/-- In a DVR, inverting a submonoid of nonzero elements containing a nonunit
already produces the field of fractions. -/
theorem cartierDVR_fractionRing {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing K] [Algebra R K] (M : Submonoid R) [IsLocalization M K]
    (nonzero : M ≤ nonZeroDivisors R) {d : R} (hd : d ∈ M) (nonunit : ¬ IsUnit d) :
    IsFractionRing R K := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have div : π ∣ d := by
    apply Ideal.mem_span_singleton.mp
    rw [← hπ.maximalIdeal_eq]
    exact nonunit
  apply IsLocalization.of_le_of_exists_dvd M _ nonzero
  intro a ha
  obtain ⟨n,hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible
    (mem_nonZeroDivisors_iff_ne_zero.mp ha) hπ
  exact ⟨d^n,M.pow_mem hd n,hn.dvd.trans (pow_dvd_pow_of_dvd div n)⟩

variable {X Y : Scheme.{0}} (f : X ⟶ Y) {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (p : Spec (.of Ω) ⟶ Y)
local notation "Φ" => Scheme.pointSmallEtale p
local notation "rings" => (Φ).presheafFiber (A := CommRingCat.{0})
local notation "units" => (Φ).presheafFiber (A := AddCommGrpCat.{0})
local notation "regular" => etaleRingSections Y
local notation "generic" => etaleGenericRingSections f

theorem etaleCartierUnitGerms_naturality :
    (units).map (etaleUnitsRestriction f).hom ≫ etaleUnitGermsHom p generic =
      etaleUnitGermsHom p regular ≫ ringUnitsFunctor.map ((rings).map (etaleRingRestriction f)) := by
  apply (Φ).presheafFiber_hom_ext
  intro U x
  apply AddCommGrpCat.hom_ext
  ext a : 1
  change etaleUnitGermsHom p generic ((units).map (etaleUnitsRestriction f).hom
    ((Φ).toPresheafFiber U x (etaleUnits Y).obj a)) = _
  rw [(Φ).toPresheafFiber_naturality_apply]
  change etaleUnitGermsHom p generic ((Φ).toPresheafFiber U x (generic ⋙ ringUnitsFunctor)
    ((etaleUnitsRestriction f).hom.app (op U) a)) = Additive.ofMul (Units.map _ ((etaleUnitGermsHom p regular
    ((Φ).toPresheafFiber U x (regular ⋙ ringUnitsFunctor) a)).toMul))
  rw [etaleUnitGermsHom_germ,etaleUnitGermsHom_germ]
  apply Units.ext
  exact ((Φ).toPresheafFiber_naturality_apply (etaleRingRestriction f) U x a.toMul.val).symm

abbrev etaleCartierRingGerm := (rings).obj regular
abbrev etaleCartierGenericRingGerm := (rings).obj generic

/-- A discrete valuation geometric ring germ whose generic ring is its field
of fractions has a canonical integer Cartier order. -/
def etaleCartierStalkOrder
    [IsDomain (etaleCartierRingGerm p)] [IsDiscreteValuationRing (etaleCartierRingGerm p)]
    (hf : (nonZeroDivisors (etaleCartierRingGerm p)).IsLocalizationMap
        ((rings).map (etaleRingRestriction f)).hom) :
    ((Φ).sheafFiber (A := AddCommGrpCat.{0})).obj (cokernel (etaleUnitsRestriction f)) ≃+ ℤ := by
  let R := etaleCartierRingGerm p
  let K := etaleCartierGenericRingGerm f p
  let := ((rings).map (etaleRingRestriction f)).hom.toAlgebra
  let : IsFractionRing R K := ⟨hf⟩
  let : Field K := IsFractionRing.toField R
  let u := ringUnitsFunctor.map ((rings).map (etaleRingRestriction f))
  let A := (Φ).sheafFiber (A := AddCommGrpCat.{0})
  let r : A.obj (etaleUnits Y) ≅ ringUnitsFunctor.obj ((rings).obj regular) :=
    (etaleUnitGermsEquiv p regular).toAddCommGrpIso
  let g : A.obj (((etaleBaseChange f).sheafPushforwardContinuous AddCommGrpCat.{0}
      Y.smallEtaleTopology X.smallEtaleTopology).obj (etaleUnits X)) ≅
      ringUnitsFunctor.obj ((rings).obj generic) :=
    (etaleUnitGermsEquiv p generic).toAddCommGrpIso
  exact ((PreservesCokernel.iso A (etaleUnitsRestriction f) ≪≫
    cokernel.mapIso _ u r g (etaleCartierUnitGerms_naturality f p) ≪≫
    AddCommGrpCat.cokernelIsoQuotient u).addCommGroupIsoToAddEquiv).trans (cartierLocalDivisorEquiv R K)

/-- At a nongeneric point with DVR geometric local ring, the generic-function
ring germ is the fraction field via its actual restriction map. -/
theorem etaleCartierAffine_isFractionRingMap [IsIntegral Y] [IsAffine Y]
    [IsDomain (etaleCartierRingGerm p)] [IsDiscreteValuationRing (etaleCartierRingGerm p)]
    (hp : p default ≠ genericPoint Y) :
    (nonZeroDivisors (etaleCartierRingGerm p)).IsLocalizationMap
      ((rings).map (etaleRingRestriction (genericInclusion Y))).hom := by
  let R := etaleCartierRingGerm p
  let K := etaleCartierGenericRingGerm (genericInclusion Y) p
  let M := (nonZeroDivisors Γ(Y,⊤)).map (baseEtaleRingHom p).toMonoidHom
  let := ((rings).map (etaleRingRestriction (genericInclusion Y))).hom.toAlgebra
  have : IsLocalization M K := ⟨etaleGenericRingStalk_localization p⟩
  have le : M ≤ nonZeroDivisors R := by
    rintro _ ⟨a,ha,rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (fun h ↦
      (mem_nonZeroDivisors_iff_ne_zero.mp ha) (baseEtaleRingHom_injective p (h.trans (map_zero _).symm)))
  have frac : IsFractionRing R K := by
    obtain ⟨d,hd,hu⟩ := exists_nonunit_baseEtaleRingHom p hp
    exact cartierDVR_fractionRing M le
      (show baseEtaleRingHom p d ∈ M from ⟨d,mem_nonZeroDivisors_iff_ne_zero.mpr hd,rfl⟩) hu
  exact frac.toIsLocalizationMap

/-- On an affine integral scheme, away from the generic point the Cartier
stalk is canonically integral whenever the actual geometric local ring is a DVR. -/
def etaleCartierAffineNonGenericStalkOrder [IsIntegral Y] [IsAffine Y]
    [IsDomain (etaleCartierRingGerm p)] [IsDiscreteValuationRing (etaleCartierRingGerm p)]
    (hp : p default ≠ genericPoint Y) :
    ((Φ).sheafFiber (A := AddCommGrpCat.{0})).obj (etaleCartierSequence Y).X₃ ≃+ ℤ :=
  etaleCartierStalkOrder (genericInclusion Y) p (etaleCartierAffine_isFractionRingMap p hp)

end DimensionGrowth.EtaleCompactSections
