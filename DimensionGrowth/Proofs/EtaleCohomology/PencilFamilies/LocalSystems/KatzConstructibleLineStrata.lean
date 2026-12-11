/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Construction.KatzBoundedPrincipalOpen
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Monodromy.KatzCyclicStratumModel
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.NoetherianStratification
import Mathlib.AlgebraicGeometry.Morphisms.Immersion

/-! Uniform control of the open on which a line through the coefficient
space factors scheme-theoretically through a single constructible stratum. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits PrimeSpectrum Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Katz
attribute [local instance] moduleCat_hasLimitsOfSize
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

private theorem factorImmersionOfReduced {X Y Z : Scheme.{0}} (f : X ⟶ Z) [IsImmersion f]
    (g : Y ⟶ Z) [IsReduced Y] (inside : Set.range g ⊆ Set.range f) : ∃ h : Y ⟶ X, h ≫ f = g := by
  let a := pullback.snd f g
  have onto : Function.Surjective a := by
    intro y
    obtain ⟨x,eq⟩ := inside ⟨y,rfl⟩
    obtain ⟨z,_,hz⟩ := Scheme.Pullback.exists_preimage_pullback x y eq
    exact ⟨z,hz⟩
  have : Surjective a := ⟨onto⟩
  have : IsClosedImmersion a := .of_isPreimmersion _ (by rw [Set.range_eq_univ.mpr onto]; exact isClosed_univ)
  have : IsIso a := isIso_of_isClosedImmersion_of_surjective a
  exact ⟨inv a ≫ pullback.fst f g,by rw [Category.assoc,pullback.condition,IsIso.inv_hom_id_assoc]⟩

variable {R : Type} [CommRing R] [IsNoetherianRing R] (B : BigEtaleSite.{0})
    (mem : B.Contains (Spec (.of R)))
local notation "X" => B.obj (Spec (.of R)) mem
local notation "j" D:arg => Spec.map (CommRingCat.ofHom (algebraMap _ (Localization.Away D)))

/-- On the same bounded principal open the map to the coefficient space
lifts through the stratum as a morphism of schemes. -/
theorem stratification_boundedLine (s : ConstructibleStratification B (X) ⊤) (w : R → ℕ) :
    ∃ N : ℕ, ∀ (K : Type) [Field K] (φ : R →+* Polynomial K), (∀ a, (φ a).natDegree ≤ w a) →
      ∃ (i : Fin s.n) (D : Polynomial K), D ≠ 0 ∧ D.natDegree ≤ N ∧
        ∃ h : Spec (.of (Localization.Away D)) ⟶ (s.piece i).obj,
          h ≫ B.inclusion.map (s.inclusion i) = (j D) ≫ Spec.map (CommRingCat.ofHom φ) := by
  let u (i : Fin s.n) := B.inclusion.map (s.inclusion i)
  let S (i : Fin s.n) : Set (PrimeSpectrum R) := Set.range (u i).base
  have hc (i : Fin s.n) : Topology.IsConstructible (S i) := by
    have : IsImmersion (u i) := s.isImmersion i
    exact AlgebraicGeometry.isConstructible_of_isLocallyClosed (u i).isLocallyClosed_range
  have cover (x : PrimeSpectrum R) : ∃ i, x ∈ S i := Set.mem_iUnion.mp (s.covers ▸ Set.mem_univ x)
  obtain ⟨N,bound⟩ := constructibleCover_boundedPrincipal S hc cover w
  refine ⟨N,fun K _ φ size ↦ ?_⟩
  obtain ⟨i,D,nz,deg,hD⟩ := bound K φ size
  have : IsImmersion (u i) := s.isImmersion i
  have : IsDomain (Localization.Away D) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors _ (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero nz))
  refine ⟨i,D,nz,deg,factorImmersionOfReduced (u i) _ ?_⟩
  rintro _ ⟨z,rfl⟩
  apply hD
  exact (PrimeSpectrum.localization_away_comap_range (Localization.Away D) D).le ⟨z,rfl⟩

variable {Λ : Type} [CommRing Λ]
attribute [local instance] SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

local instance constructibleLineWeakSheafify (Z : Scheme.{0}) (W : Z.Etale) :
    HasWeakSheafify (Z.smallEtaleTopology.over W) (ModuleCat.{1} Λ) :=
  letI := hasSheafify_over_moduleCat.{1,0,0,1} Z.smallEtaleTopology Λ W
  inferInstance

/-- A constructible sheaf on the integer coefficient space restricts to a
finite-type local system on a principal open of uniformly bounded degree. -/
theorem constructible_boundedLineLisse (F : EtaleModules.{0,0} Λ (Spec (.of R)))
    (hc : IsBigSiteConstructibleEtaleModule B (X) Λ F) (w : R → ℕ) :
    ∃ N : ℕ, ∀ (K : Type) [Field K] (φ : R →+* Polynomial K), (∀ a, (φ a).natDegree ≤ w a) →
      ∃ D : Polynomial K, D ≠ 0 ∧ D.natDegree ≤ N ∧
        IsFiniteTypeLocallyConstant.{1,0,1,0} Λ (Spec (.of (Localization.Away D))).smallEtaleTopology
          ((etaleModuleInverseImage.{0,0} Λ ((j D) ≫ Spec.map (CommRingCat.ofHom φ))).obj F) := by
  let U : (X).obj.affineOpens := ⟨⊤,isAffineOpen_top _⟩
  obtain ⟨s,hs⟩ := hc U
  obtain ⟨N,bound⟩ := stratification_boundedLine B mem s w
  refine ⟨N,fun K _ φ cap ↦ ?_⟩
  obtain ⟨i,D,nz,deg,h,fac⟩ := bound K φ cap
  let u := B.inclusion.map (s.inclusion i)
  have lc := (SmallEtale.isFiniteTypeLocallyConstant_sheafEquiv_inverse_iff B (s.piece i) Λ _).mp
    (isFiniteTypeLocallyConstant_congr _ _ (etaleModulesToSmallEtalePullbackIso B Λ (s.inclusion i) F).symm (hs i))
  refine ⟨D,nz,deg,?_⟩
  rw [← fac]
  exact isFiniteTypeLocallyConstant_congr _ _ ((etaleModuleInverseImageCompIso.{0,0} Λ h u).app F).symm
    (finiteTypeLisse_inverseImage h Λ _ lc)

end DimensionGrowth.Katz
