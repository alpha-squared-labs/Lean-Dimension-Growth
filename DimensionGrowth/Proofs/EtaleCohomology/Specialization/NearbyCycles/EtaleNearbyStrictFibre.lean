/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleNearbySpecializationUnit
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleStrictQcqsModuleSections

/-! The geometric strict-local fibre computing nearby cycles for a quasi-compact quasi-separated generic-fibre morphism. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite HomologicalComplex
namespace DimensionGrowth.EtaleNearbyCycles
open EtaleCompactSections EtaleBaseChange EtaleField
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R : Type} [CommRing R] {X U Z : Scheme.{0}} (j : U ⟶ X) [QuasiCompact j] [QuasiSeparated j]
  (i : Z ⟶ X) (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R))
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ Z)
local notation "M" => ModuleCat.{0} R
local notation "P" => (Scheme.pointSmallEtale z).sheafFiber (A := M)
local notation "C" => (Over.pullback j).mapCone (EtaleBaseChange.chartOverCone (z ≫ i))
local notation "Γs" => (sheafSections (C).pt.left.smallEtaleTopology (M)).obj (op (baseObject (C).pt.left))
local notation "G" => (arithmeticPullback j (M)).obj F

/-- Cohomology of the given coefficient sheaf on the strict-local generic fibre. -/
abbrev strictFibreCohomology (q : ℕ) : ModuleCat.{0} R :=
  ((Γs).rightDerived q).obj ((arithmeticPullback (C).pt.hom (M)).obj (G))

/-- For a qcqs generic-fibre morphism, the stalk of R^qΨ is the cohomology of the
pullback of the geometric generic fibre to the strict localization at z. -/
def nearbyStalk_strictFibre (q : ℕ) :
    (P).obj ((nearby j i F).homology q) ≅
      strictFibreCohomology j i F z q :=
  (P).mapIso (nearbyCohomology j i F q) ≪≫
    (arithmeticPullbackStalk i (M) z).app (((push j R).rightDerived q).obj (G)) ≪≫
    EtaleBaseChange.strictFibre_qcqsHigherStalk (z ≫ i) j (G) q

/-- Restriction from a germ of the coefficients to ordinary sections on the
strict-local generic fibre, formed with the inverse-image adjunction. -/
def strictFibreRestriction :
    (Scheme.pointSmallEtale (z ≫ i)).sheafFiber.obj F ⟶ (Γs).obj ((arithmeticPullback (C).pt.hom (M)).obj (G)) :=
  (Scheme.pointSmallEtale (z ≫ i)).sheafFiber.map
    (((etaleBaseChange j).sheafAdjunctionContinuous (M) X.smallEtaleTopology U.smallEtaleTopology).unit.app F) ≫
      strictDirectImageSectionMap (z ≫ i) j (G)

/-- The degree-zero specialization on the actual stalk complexes agrees with restriction of
germs to the strict-local fibre, including the map on coefficients. -/
def specializationZeroStrictFibreArrow :
    Arrow.mk (homologyMap (((P).mapHomologicalComplex (.up ℤ)).map (specialization j i F)) 0) ≅
      Arrow.mk (strictFibreRestriction j i F z) := by
  let b := strictDirectImageSectionMap (z ≫ i) j (G)
  have : IsIso b := (ConcreteCategory.isIso_iff_bijective _).mpr
    (strictDirectImageSectionMap_qcqs_bijective (z ≫ i) j (G))
  exact specializationZeroStalkArrow j i F z ≪≫ Arrow.isoMk (Iso.refl _) (asIso b) (by simp [b,strictFibreRestriction])

/-- The positive-degree part of local acyclicity may be checked on this strict
fibre, with the original module sheaf, independently of the resolution of RΨ. -/
theorem vanishingStalk_zero_of_strictFibre
    (unit : IsIso (strictFibreRestriction j i F z))
    (acyclic : ∀ n : ℕ, 0 < n → IsZero (((Γs).rightDerived n).obj ((arithmeticPullback (C).pt.hom (M)).obj (G))))
    (q : ℤ) : IsZero ((P).obj ((vanishing j i F).homology q)) :=
  vanishingStalk_zero_of_degreeZero_and_positive j i F z
    (((MorphismProperty.isomorphisms (ModuleCat.{0} R)).arrow_mk_iso_iff (specializationZeroStrictFibreArrow j i F z)).mpr unit)
    (fun n pos ↦ (acyclic n pos).of_iso (nearbyStalk_strictFibre j i F z n)) q

end DimensionGrowth.EtaleNearbyCycles
