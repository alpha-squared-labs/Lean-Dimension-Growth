/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleNearbyEtaleChart
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleVanishingNearbyComparison
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleNearbySpecializationUnit

/-! Étale locality of vanishing of the original finite constant specialization,
as used on the smooth locus of the Katz pencil. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomologicalComplex
namespace DimensionGrowth.EtaleNearbyCycles
open EtaleCompactSections EtaleBaseChange
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R : Type} [CommRing R] {X U Z X' U' Z' : Scheme.{0}}
local notation "M" => ModuleCat.{0} R
variable {Ω : Type} [Field Ω] [IsSepClosed Ω]

private def nearbyCoeffIso (j : U ⟶ X) (i : Z ⟶ X) {F G : Sheaf X.smallEtaleTopology M} (e : F ≅ G) (q : ℕ) :
    (nearby j i F).homology q ≅ (nearby j i G).homology q :=
  nearbyCohomology j i F q ≪≫ (arithmeticPullback i M).mapIso
    (((push j R).rightDerived q).mapIso ((arithmeticPullback j M).mapIso e)) ≪≫ (nearbyCohomology j i G q).symm

variable {j : U ⟶ X} (i : Z ⟶ X) {k : X' ⟶ X} [Etale k]
  {b : U' ⟶ U} {j' : U' ⟶ X'} (sq : IsPullback j' b k j) (i' : Z' ⟶ X')
  (s : Spec (.of Ω) ⟶ Z) (s' : Spec (.of Ω) ⟶ Z') (hs : s ≫ i = (s' ≫ i') ≫ k)
  (N : ModuleCat.{0} R) [Finite N]
local notation "FC" V:arg => (constantSheaf (Scheme.smallEtaleTopology V) M).obj N
local notation "P" => (Scheme.pointSmallEtale s).sheafFiber (A := M)
local notation "P'" => (Scheme.pointSmallEtale s').sheafFiber (A := M)

include sq hs in
/-- All vanishing-cycle stalks for a finite constant coefficient vanish at the
point if they vanish on one étale neighbourhood of the total space. The
geometric point of the special member can be specified on either model. -/
theorem vanishingStalk_zero_of_etaleChart
    (van : ∀ t : ℤ, IsZero ((P').obj ((vanishing j' i' (FC X')).homology t))) (q : ℤ) :
    IsZero ((P).obj ((vanishing j i (FC X)).homology q)) := by
  let E (t : ℕ) := nearbyStalk_etaleChart i sq i' s s' hs (FC X) t ≪≫
    (P').mapIso (nearbyCoeffIso j' i' (arithmeticPullbackConstant M k N) t) ≪≫
    (nearbyStalkIso_of_vanishing j' i' (FC X') s' van t).symm
  let D := (arithmeticPullback i' M).obj (FC X')
  let P₀ := (Scheme.pointSmallEtale (s ≫ i)).sheafFiber (A := M)
  let G := (arithmeticPullback j M).obj (FC X)
  let B := (push j R).obj G
  let a := P₀.map (((etaleBaseChange j).sheafAdjunctionContinuous M X.smallEtaleTopology U.smallEtaleTopology).unit.app (FC X))
  let d := (P).mapIso (nearbyCohomology j i (FC X) 0) ≪≫ (arithmeticPullbackStalk i M s).app _ ≪≫
    P₀.mapIso ((push j R).rightDerivedZeroIsoSelf.app G)
  let e : P₀.obj B ≅ N := d.symm ≪≫ E 0 ≪≫ (P').mapIso (singleObjHomologySelfIso (.up ℤ) 0 D) ≪≫
    (arithmeticPullbackStalk i' M s').app (FC X') ≪≫ (Scheme.pointSmallEtale (s' ≫ i')).sheafFiberConstantSheafIso N
  let left := (Scheme.pointSmallEtale (s ≫ i)).sheafFiberConstantSheafIso N
  let eqv := (left ≪≫ e.symm).toLinearEquiv.toEquiv
  have : Finite (P₀.obj (FC X)) := Finite.of_equiv N left.symm.toLinearEquiv.toEquiv
  have injective : Function.Injective a := by
    by_cases h : (s ≫ i) default ∈ closure (Set.range j)
    · exact (ModuleCat.mono_iff_injective _).mp (constantUnit_stalk_mono j (s ≫ i) N h)
    · have : Subsingleton (P₀.obj B) := ModuleCat.isZero_iff_subsingleton.mp (directImageStalk_zero_off_closure j (s ≫ i) h G)
      have trivial : Subsingleton (P₀.obj (FC X)) := eqv.injective.subsingleton
      exact fun x y _ ↦ trivial.elim x y
  have aIso : IsIso a := (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨injective,(Finite.injective_iff_surjective_of_equiv eqv).mp injective⟩
  apply vanishingStalk_zero_of_degreeZero_and_positive j i (FC X) s
    (((MorphismProperty.isomorphisms M).arrow_mk_iso_iff (specializationZeroStalkArrow j i (FC X) s)).mpr aIso) _ q
  intro t ht
  exact ((P').map_isZero (isZero_single_obj_homology (.up ℤ) 0 D t (by omega))).of_iso (E t)

end DimensionGrowth.EtaleNearbyCycles
