/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.CartierDivisors.EtaleCartierPicard
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleFieldHilbert90Restriction
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleGenericBrauerDerived
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleGenericBrauerFieldPoints
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleGenericBrauerLeray
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtalePullbackLocallyConstant

/-! Restriction of cohomology of units to a field-valued point.
Hilbert 90 supplies the direct-image epimorphism needed for the actual
degree-two Leray map. For the generic point of an integral scheme, the
remaining kernel is precisely the image of Cartier divisor cohomology. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleCompactSections

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "Ab" => AddCommGrpCat.{0}
variable {L : Type} [Field L] {Y : Scheme.{0}} (f : Spec (.of L) ⟶ Y)
local notation "S" => Spec (.of L)
local notation "J" => (S).smallEtaleTopology
local notation "u" => etaleBaseChange f
local notation "pf" => (u).sheafPushforwardContinuous Ab Y.smallEtaleTopology J
local notation "Gm" => etaleUnits (S)

/-- Direct image along a field-valued point preserves the epimorphism
of every short exact sequence whose kernel is the unit sheaf. -/
theorem fieldPoint_unitsKernel_pushforward_epi {E Q : Sheaf (J) Ab}
    (i : Gm ⟶ E) (π : E ⟶ Q) (w : i ≫ π = 0) (ex : (ShortComplex.mk i π w).ShortExact) :
    Epi ((pf).map π) := by
  let t := (pf).map π
  have all (U : Y.Etaleᵒᵖ) : Epi (t.hom.app U) :=
    (AddCommGrpCat.epi_iff_surjective _).mpr
      (EtaleField.fieldEtale_section_surjective ((u).obj U.unop) π
        (fun M _ v _ ↦ EtaleField.unitsKernel_etaleField_surjective L M v i π w ex))
  have : Epi t.hom := NatTrans.epi_of_epi_app _
  exact inferInstanceAs (Epi t)

local instance : PreservesLimitsOfSize.{0,0} (pf) :=
  ((u).sheafAdjunctionContinuous Ab Y.smallEtaleTopology J).rightAdjoint_preservesLimits
local instance : (pf).Additive := (pf).additive_of_preserves_binary_products

/-- Hilbert 90 on the small étale site of a field implies that its
actual first higher direct image of units is zero. -/
theorem fieldPoint_units_firstHigherDirectImage :
    IsZero (((pf).rightDerived 1).obj Gm) :=
  EtaleBrauerLeray.isZero_rightDerived_one_of_shortExact (pf) Gm
    (fieldPoint_unitsKernel_pushforward_epi f)

local instance : PreservesFiniteLimits (arithmeticPullback f Ab) := pullbackAbelianFiniteLimits f
local instance : PreservesColimitsOfSize.{0,0} (arithmeticPullback f Ab) :=
  ((u).sheafAdjunctionContinuous Ab Y.smallEtaleTopology J).leftAdjoint_preservesColimits
local instance : (arithmeticPullback f Ab).Additive :=
  (arithmeticPullback f Ab).additive_of_preserves_binary_products

/-- The Leray edge homomorphism for the actual étale pushforward of the
unit sheaf along a field-valued point. -/
def fieldPointBrauerEdge : Sheaf.H.{0} ((pf).obj Gm) 2 →+ Sheaf.H.{0} Gm 2 :=
  EtaleBrauerLeray.lerayEdge ((u).sheafAdjunctionContinuous Ab Y.smallEtaleTopology J)
    (arithmeticPullbackConstant Ab f (AddCommGrpCat.of (ULift.{0} ℤ))).inv Gm 2

theorem fieldPointBrauerEdge_injective : Function.Injective (fieldPointBrauerEdge f) :=
  EtaleBrauerLeray.lerayEdge_two_injective _ _ _
    (fieldPoint_unitsKernel_pushforward_epi f _ _ _ (TauCeti.cokernelSequence_shortExact (Injective.ι Gm)))

variable (C : Scheme.{0}) [IsIntegral C]
local notation "D" => etaleCartierSequence C

/-- Restrict regular units to generic units, then pull cohomology back
along the generic point and apply the adjunction counit. -/
def genericBrauerRestriction :
    Sheaf.H.{0} (etaleUnits C) 2 →+ Sheaf.H.{0} (etaleUnits (Spec C.functionField)) 2 :=
  (fieldPointBrauerEdge (genericInclusion C)).comp (Sheaf.H.map (D).f 2)

/-- The kernel of restriction to the generic field equals the image of
H¹ of the actual Cartier divisor quotient on the original étale site. -/
theorem genericBrauerRestriction_kernel :
    (genericBrauerRestriction C).ker =
      (Sheaf.H.δ (etaleCartierSequence_shortExact C) 1 2 rfl).range := by
  ext x
  change fieldPointBrauerEdge (genericInclusion C) (Sheaf.H.map (D).f 2 x) = 0 ↔ _
  rw [← map_zero (fieldPointBrauerEdge (genericInclusion C)),
    (fieldPointBrauerEdge_injective (genericInclusion C)).eq_iff]
  exact Sheaf.H.exact_δ_map (etaleCartierSequence_shortExact C) 1 2 rfl x

/-- Vanishing of Cartier divisor H¹ implies the usual generic
injection on cohomological Brauer classes. -/
theorem genericBrauerRestriction_injective
    (van : Subsingleton (Sheaf.H.{0} (D).X₃ 1)) : Function.Injective (genericBrauerRestriction C) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have hk : x ∈ (genericBrauerRestriction C).ker := hx
  rw [genericBrauerRestriction_kernel] at hk
  obtain ⟨a,ha⟩ := hk
  exact ha.symm.trans ((congrArg _ (van.elim a 0)).trans (map_zero _))

/-- The two-torsion Brauer input of the curve Kummer trace follows
from Cartier divisor H¹ and the corresponding statement for its field. -/
theorem curve_units_H2_two_torsion_of_generic
    (van : Subsingleton (Sheaf.H.{0} (D).X₃ 1))
    (field : ∀ b : Sheaf.H.{0} (etaleUnits (Spec C.functionField)) 2, 2 • b = 0 → b = 0)
    (b : Sheaf.H.{0} (etaleUnits C) 2) (two : 2 • b = 0) : b = 0 := by
  apply genericBrauerRestriction_injective C van
  rw [map_zero]
  apply field
  rw [← map_nsmul, two, map_zero]

end DimensionGrowth.EtaleCompactSections
