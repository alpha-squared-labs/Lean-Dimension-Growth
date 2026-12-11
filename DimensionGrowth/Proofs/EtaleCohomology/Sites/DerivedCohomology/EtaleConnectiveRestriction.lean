/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleStrictLocalHypercohomology
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleHypercohomologyDevissage
public import StacksFrontier.Algebra.Homology.DerivedCategory.BoundedBelowCoreflection
import all DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleNearbyHypercohomologyRestriction

/-! Restriction on a connective complex from ordinary cohomology on the cohomology sheaves. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedCategory HomologicalComplex
namespace DimensionGrowth.EtaleNearbyCycles
open EtaleCompactSections EtaleBaseChange DerivedHomRestriction
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
attribute [local instance] HasDerivedCategory.standard pullback_finiteLimits
variable {R : Type} [CommRing R] {X Z : Scheme.{0}} (i : Z ⟶ X)
local notation "M" => ModuleCat.{0} R
local notation "Sh" T:arg => Sheaf (Scheme.smallEtaleTopology T) M
local notation "U" T:arg => (constantSheaf (Scheme.smallEtaleTopology T) M).obj (ModuleCat.of R R)
local notation "src" n:arg => (singleFunctor (Sh X) n).obj (U X)
local notation "P" => arithmeticPullback i M
local notation "D" => (arithmeticPullback i M).mapDerivedCategory

private theorem restriction_iff_map (K : CochainComplex (Sh X) ℤ) (m : ℤ) :
    Function.Bijective (hypercohomologyRestriction i m K) ↔
      Function.Bijective ((D).map : (src m ⟶ Q.obj K) → _) := by
  let e := (constantSourceIso (R := R) i m).homCongr ((P).mapDerivedCategoryFactors.app K)
  exact Function.Bijective.of_comp_iff' e.bijective _

private theorem pullbackSourceLE (m : ℤ) : ((D).obj (src m)).IsLE m := by
  let e : (D).obj (src m) ≅ (singleFunctor (Sh Z) m).obj ((P).obj (U X)) :=
    ((P).mapDerivedCategorySingleFunctor m).app (U X)
  exact TStructure.t.isLE_of_iso e.symm m

private theorem map_single_bijective (F : Sh X)
    (rest : ∀ n : ℕ, IsIso (derivedSectionsPullback i F n)) (m : ℤ) :
    Function.Bijective ((D).map : (src m ⟶ (singleFunctor (Sh X) 0).obj F) → _) := by
  by_cases hm : 0 ≤ m
  · lift m to ℕ using hm
    exact (restriction_iff_map i _ m).mp (hypercohomologyRestriction_single_bijective i F m (rest m))
  · have srcLE : ((D).obj (src m)).IsLE m :=
      pullbackSourceLE i m
    have dstGE : ((D).obj ((singleFunctor (Sh X) 0).obj F)).IsGE 0 :=
      (P).isGE_obj_mapDerivedCategory _ 0 inferInstance
    have z : ∀ f : src m ⟶ (singleFunctor (Sh X) 0).obj F, f = 0 := fun f ↦
      TStructure.t.zero_of_isLE_of_isGE f m 0 (by omega) inferInstance inferInstance
    refine ⟨fun x y _ ↦ (z x).trans (z y).symm, fun y ↦ ⟨0, ?_⟩⟩
    rw [Functor.map_zero, TStructure.t.zero_of_isLE_of_isGE y m 0 (by omega) srcLE dstGE]

/-- Ordinary restriction on the cohomology sheaves in degrees zero through m suffices
for the actual hypercohomology restriction of a connective complex in degree m. -/
theorem restriction_bijective_of_connective (K : CochainComplex (Sh X) ℤ) (m : ℕ)
    (lo : (Q.obj K).IsGE 0) (h : ∀ j : ℤ, 0 ≤ j → j ≤ m → ∀ n : ℕ,
      IsIso (derivedSectionsPullback i ((homologyFunctor (Sh X) j).obj (Q.obj K)) n)) :
    Function.Bijective (hypercohomologyRestriction i m K) := by
  apply (restriction_iff_map i K m).mpr
  apply map_bijective_of_connective (D) (src (m:ℤ)) (Q.obj K) m lo inferInstance
    (pullbackSourceLE i (m:ℤ))
    ((P).isGE_obj_mapDerivedCategory)
  intro j hj hjm k
  let r := (m : ℤ)+k
  let e := ((singleFunctors (Sh X)).shiftIso k (m:ℤ) r (by dsimp [r]; omega)).app (U X)
  exact map_bijective_of_iso (D) e (Iso.refl _) (map_bijective_shift (D) k
    (map_single_bijective i _ (h j hj hjm) r))

end DimensionGrowth.EtaleNearbyCycles
