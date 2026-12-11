/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzProperLineConstructibility
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.SmallEtaleSitePresentation
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.GenericTrivializationFinite
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.CoefficientHypotheses
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleComplexes.EtaleModulesCtfPullback
import Mathlib.RingTheory.Localization.Away.Basic

/-! The local systems on the parameter line in Katz, Corollary 14.
At every finite cyclic precision, the original proper direct image is
locally constant with finite type values on a nonempty principal open. -/

public noncomputable section
open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Katz
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {K : Type} [Field K] {X : Scheme.{0}}
local notation "Y" => Spec (.of (Polynomial K))
variable (f : X ⟶ Spec (CommRingCat.of (Polynomial K))) [IsProper f] (m : ℕ) [NeZero m]
local notation "Λ" => ZMod m
local notation "M" => ModuleCat.{1} (Λ)
local notation "cst" => (constantSheaf X.smallEtaleTopology (M)).obj (ModuleCat.of (Λ) (ULift.{1} (Λ)))
local notation "F" i:arg => ((etaleModuleDirectImage.{0,0} (Λ) f).rightDerived i).obj (cst)
local notation "B" => BigEtaleSite.ofSet ({X,(Y)} : Set Scheme.{0})
local notation "S" => (B).obj (Y) (BigEtaleSite.contains_ofSet _ (Set.mem_insert_of_mem _ (Set.mem_singleton (Y))))
local notation "U" D:arg => (Spec (CommRingCat.of (Localization.Away D)) : Scheme.{0})
local notation "j" D:arg => Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) (Localization.Away D)))

local instance (Z : Scheme.{0}) (V : Z.Etale) : HasWeakSheafify (Z.smallEtaleTopology.over V) (M) :=
  letI := hasSheafify_over_moduleCat.{1,0,0,1} Z.smallEtaleTopology (Λ) V
  inferInstance

/-- The cyclic higher direct images in any prescribed finite set of degrees
are locally constant together on one nonempty principal open. -/
private theorem principalLisse_in_degrees (degrees : Finset ℕ) : ∃ D : Polynomial K, D ≠ 0 ∧ ∀ i ∈ degrees,
    IsFiniteTypeLocallyConstant.{1,0,1,0} (Λ) (U D).smallEtaleTopology ((etaleModuleInverseImage.{0,0} (Λ) (j D)).obj (F i)) := by
  classical
  let G (i : ℕ) := (etaleModulesToSmallEtale (B) (S) (Λ)).obj (F i)
  obtain ⟨V,u,hu,hV,lc⟩ := exists_isOpenImmersion_forall_isFiniteTypeLocallyConstant (B) (Λ) degrees (S) G
    (fun i _ ↦ properLine_constructible f m i)
  let x : PrimeSpectrum (Polynomial K) := ((B).inclusion.map u) (Classical.choice hV)
  have pt : x ∈ Set.range ((B).inclusion.map u).base := ⟨_,rfl⟩
  obtain ⟨_,⟨D,rfl⟩,mem,inside⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp
    ((B).inclusion.map u).isOpenEmbedding.isOpen_range x pt
  have nz : D ≠ 0 := by rintro rfl; exact mem x.asIdeal.zero_mem
  have range : Set.range (j D).base = (PrimeSpectrum.basicOpen D : Set (PrimeSpectrum (Polynomial K))) :=
    PrimeSpectrum.localization_away_comap_range (Localization.Away D) D
  let T := (B).obj (U D) (Scheme.size_lt_of_mono_of_isStrongPrelimit (B).cutoff_isStrongPrelimit (j D) (S).property)
  let v : T ⟶ V := ObjectProperty.homMk (IsOpenImmersion.lift ((B).inclusion.map u) (j D) (range ▸ inside))
  let h : T ⟶ (S) := ObjectProperty.homMk (j D)
  have comp : v ≫ u = h := (B).inclusion.map_injective (IsOpenImmersion.lift_fac _ _ _)
  refine ⟨D,nz,fun i hi ↦ ?_⟩
  have lc' := isFiniteTypeLocallyConstant_smallEtaleSheafPullback.{1,0,0} (B) (Λ) v _ (lc i hi)
  let c := (smallEtaleSheafPullbackCompIso (B) T V (S) v u (M)).app (G i)
  rw [comp] at c
  apply (SmallEtale.isFiniteTypeLocallyConstant_sheafEquiv_inverse_iff (B) T (Λ) _).mp
  have := SmallEtale.hasWeakSheafify_over_moduleCat.{0,0,0} (B) (Λ) T
  exact isFiniteTypeLocallyConstant_congr.{0,1,1,0} _ _ (c ≪≫ (etaleModulesToSmallEtalePullbackIso (B) (Λ) h (F i)).symm) lc'

/-- For every fixed cyclic modulus, a single principal open of the original
parameter line works for all direct-image degrees, including those with zero stalk. -/
theorem properLine_principalLisse : ∃ D : Polynomial K, D ≠ 0 ∧ ∀ i : ℕ,
    IsFiniteTypeLocallyConstant.{1,0,1,0} (Λ) (U D).smallEtaleTopology
      ((etaleModuleInverseImage.{0,0} (Λ) (j D)).obj (F i)) := by
  obtain ⟨N,vanish⟩ := properLine_eventuallyZero f m
  obtain ⟨D,nz,lisse⟩ := principalLisse_in_degrees f m (Finset.range (N+1))
  refine ⟨D,nz,fun i ↦ ?_⟩
  by_cases hi : i ≤ N
  · exact lisse i (Finset.mem_range.mpr (by omega))
  · let pb := etaleModuleInverseImage.{0,0} (Λ) (j D)
    have := (etaleModuleInverseImageAdj.{0,0} (Λ) (j D)).isLeftAdjoint
    have : pb.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_isLeftAdjoint pb
    let P : ObjectProperty (EtaleModules.{0,0} (Λ) (U D)) := IsFiniteTypeLocallyConstantModuleSheaf.{0,1,0} (U D).smallEtaleTopology (Λ)
    exact P.prop_of_isZero (Functor.map_isZero pb (vanish i (by omega)))

end DimensionGrowth.Katz
