/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.LocalSystems.KatzConstructibleLineStrata
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzProperLineConstructibility
import Mathlib.Algebra.Polynomial.BigOperators

/-! One uniform bound for the exceptional polynomial of every pencil
obtained by line specialization of a single proper family. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits PrimeSpectrum Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Katz
attribute [local instance] moduleCat_hasLimitsOfSize
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
local notation "j" K:arg D:arg => Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) (Localization.Away D)))
local instance uniformDirectWeakSheafify (Z : Scheme.{0}) (U : Z.Etale) (R : Type) [Ring R] :
    HasWeakSheafify (Z.smallEtaleTopology.over U) (ModuleCat.{1} R) :=
  letI := hasSheafify_over_moduleCat.{1,0,0,1} Z.smallEtaleTopology R U
  inferInstance

private theorem principalDvdLift {K : Type} [Field K] {A D : Polynomial K} (div : A ∣ D) :
    ∃ h : Spec (.of (Localization.Away D)) ⟶ Spec (.of (Localization.Away A)), h ≫ (j K A) = (j K D) := by
  have inside : basicOpen D ≤ basicOpen A :=
    (basicOpen_le_basicOpen_iff D A).mpr (Ideal.le_radical (Ideal.mem_span_singleton.mpr div))
  have range : Set.range (j K D).base ⊆ Set.range (j K A).base := by
    change Set.range (comap (algebraMap (Polynomial K) (Localization.Away D))) ⊆ Set.range (comap (algebraMap (Polynomial K) (Localization.Away A)))
    rwa [localization_away_comap_range (Localization.Away D) D,localization_away_comap_range (Localization.Away A) A]
  exact ⟨IsOpenImmersion.lift _ _ range,IsOpenImmersion.lift_fac _ _ _⟩

variable {R : Type} [CommRing R] [IsNoetherianRing R] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of R)) [IsProper f] (m : ℕ) [NeZero m] (w : R → ℕ)
local notation "Y" => Spec (.of R)
local notation "Λ" => ZMod m
local notation "B" => BigEtaleSite.ofSet ({X,(Y)} : Set Scheme.{0})
local notation "mem" => BigEtaleSite.contains_ofSet _ (Set.mem_insert_of_mem _ (Set.mem_singleton (Y)))
local notation "pb" g:arg => etaleModuleInverseImage.{0,0} (Λ) g

/-- A single bound works simultaneously in every direct-image degree and for
every coefficient line whose polynomial evaluations satisfy the given degree bounds. -/
theorem properAffine_boundedLineLisse :
    ∃ N : ℕ, ∀ (K : Type) [Field K] (φ : R →+* Polynomial K), (∀ a, (φ a).natDegree ≤ w a) →
      ∃ D : Polynomial K, D ≠ 0 ∧ D.natDegree ≤ N ∧ ∀ i : ℕ,
        IsFiniteTypeLocallyConstant.{1,0,1,0} (Λ) (Spec (.of (Localization.Away D))).smallEtaleTopology (((pb ((j K D) ≫ Spec.map (CommRingCat.ofHom φ)))).obj
          (cyclicProperLevel f m i)) := by
  classical
  obtain ⟨b,hb⟩ := properAffine_eventuallyZero f m
  let I := Fin (b+1)
  choose N bound using fun t : I ↦ constructible_boundedLineLisse (B) (mem) (cyclicProperLevel f m t)
    (properAffine_constructible f m t) w
  refine ⟨∑ t, N t,fun K _ φ size ↦ ?_⟩
  choose P nz deg lisse using fun t : I ↦ bound t K φ size
  let D := ∏ t, P t
  have dD : D.natDegree ≤ ∑ t, N t := (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum (fun t _ ↦ deg t))
  refine ⟨D,Finset.prod_ne_zero_iff.mpr (fun t _ ↦ nz t),dD,fun i ↦ ?_⟩
  let g := Spec.map (CommRingCat.ofHom φ)
  by_cases hi : i ≤ b
  · let t : I := ⟨i,Nat.lt_succ_of_le hi⟩
    obtain ⟨h,eq⟩ := principalDvdLift (Finset.dvd_prod_of_mem P (Finset.mem_univ t))
    let v := (j K (P t)) ≫ g
    have comp : h ≫ v = (j K D) ≫ g := by rw [← Category.assoc,eq]
    rw [← comp]
    exact isFiniteTypeLocallyConstant_congr _ _ ((etaleModuleInverseImageCompIso.{0,0} (Λ) h v).app _).symm
      (finiteTypeLisse_inverseImage h (Λ) _ (lisse t))
  · let H := pb ((j K D) ≫ g)
    have := (etaleModuleInverseImageAdj.{0,0} (Λ) ((j K D) ≫ g)).isLeftAdjoint
    have : H.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_isLeftAdjoint H
    let Z := Spec (.of (Localization.Away D))
    let property : ObjectProperty (EtaleModules.{0,0} (Λ) Z) :=
      IsFiniteTypeLocallyConstantModuleSheaf.{0,1,0} Z.smallEtaleTopology (Λ)
    exact property.prop_of_isZero (H.map_isZero (hb i (by omega)))

end DimensionGrowth.Katz
