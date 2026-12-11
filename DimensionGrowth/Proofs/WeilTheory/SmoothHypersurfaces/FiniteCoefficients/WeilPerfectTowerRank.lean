/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.Homology.Perfect.MinimalRepresentative.LocalRing
public import StacksFrontier.Homology.Tor.DerivedExtensionScalarsTotalComp
public import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryHomology
public import Mathlib.NumberTheory.Padics.RingHoms
public import StacksFrontier.Homology.Perfect.Saturation
public import StacksFrontier.Homology.DerivedCategory.InverseSystem.PerfectTower.TraceFormula
import all StacksFrontier.Homology.DerivedCategory.InverseSystem.PerfectTower.TraceFormula
import all StacksFrontier.Homology.DerivedCategory.InverseSystem.PerfectTower.Finiteness

/-! Comparison of the integral cohomology of perfect ℓ-adic towers
from three consecutive cohomology groups of the derived residue fibre. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits CochainComplex.DerivedExtensionScalars
namespace DimensionGrowth.WeilDeformation
set_option quotPrecheck false
attribute [local instance] HasDerivedCategory.standard
variable {R : Type} [CommRing R] [IsLocalRing R]
  (K : DerivedCategory (ModuleCat.{1} R))
local notation "κ" => IsLocalRing.ResidueField R
local notation "D" => totalDerivedExtensionScalars.{0,0,1} (IsLocalRing.residue R)
local notation "H" i:arg => (DerivedCategory.homologyFunctor (ModuleCat.{1} (κ)) i).obj ((D).functor.obj K)

/-- Vanishing at the two neighbouring degrees in the derived residue
fibre suffices for the integral middle module to have precisely the
rank seen on that fibre. -/
theorem integralMiddleOfResidueNeighbours (perf : StacksDraft.PseudoCoherence.IsPseudoCoherent K)
    (i : ℤ) (lo : IsZero (H (i-1))) (hi : IsZero (H (i+1))) :
    Nonempty ((DerivedCategory.homologyFunctor (ModuleCat.{1} R) i).obj K ≅
      ModuleCat.of R (ULift.{1} (Fin (Module.finrank (κ) (H i)) → R))) := by
  obtain ⟨_,_,_,P,_,⟨terms,⟨e⟩⟩,_⟩ := StacksDraft.Perfect.exists_unique_boundedAbove_free_complex_representing.{0,1} K perf
  have hz (j : ℤ) (h : IsZero (H j)) : IsZero (P.X j) := by
    let : Subsingleton (H j) := ModuleCat.subsingleton_of_isZero h
    have z : Module.finrank (κ) (H j) = 0 := Module.finrank_zero_of_subsingleton
    have h' := (terms j).some
    rw [z] at h'
    exact (ModuleCat.isZero_of_subsingleton _).of_iso h'
  have a := P.isoHomologyπ (i-1) i (by simp) ((hz _ lo).eq_of_src _ _)
  have b := P.iCyclesIso i (i+1) (by simp) ((hz _ hi).eq_of_tgt _ _)
  exact ⟨(DerivedCategory.homologyFunctor _ i).mapIso e.symm ≪≫
    (DerivedCategory.homologyFunctorFactors (ModuleCat.{1} R) i).app P ≪≫ a.symm ≪≫ b ≪≫ (terms i).some⟩

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (ℓ : ℕ) [Fact ℓ.Prime]
local notation "R₀" => ZMod (ℓ^(0+1))
local notation "r" => PadicInt.toZModPow (p := ℓ) (0+1)
local notation "κ₀" => IsLocalRing.ResidueField ℤ_[ℓ]
def residueLevelRingIso : (κ₀) ≃+* (R₀) :=
  (Ideal.quotEquivOfEq (by rw [PadicInt.ker_toZModPow,PadicInt.maximalIdeal_eq_span_p,pow_one])).trans
    (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective (r)))

theorem residueLevelRingIso_comp : (residueLevelRingIso ℓ).symm.toRingHom.comp (r) = IsLocalRing.residue ℤ_[ℓ] := by
  ext1 t
  apply (residueLevelRingIso ℓ).injective
  exact (residueLevelRingIso ℓ).apply_symm_apply _

def exactDerivedIso {A C : Type} [CommRing A] [CommRing C] (φ : A →+* C)
    [PreservesFiniteLimits (ModuleCat.extendScalars.{0,0,1} φ)] :
    (totalDerivedExtensionScalars.{0,0,1} φ).functor ≅ (ModuleCat.extendScalars.{0,0,1} φ).mapDerivedCategory := by
  let G := ModuleCat.extendScalars.{0,0,1} φ
  let T := totalDerivedExtensionScalars.{0,0,1} φ
  have : IsIso T.comparison := Functor.isIso_of_isLeftDerivedFunctor_of_inverts T.functor T.comparison
    (W := HomologicalComplex.quasiIso (ModuleCat.{1} A) (ComplexShape.up ℤ)) (by
      intro X Y g hg
      have : QuasiIso g := hg
      change IsIso (DerivedCategory.Q.map ((G.mapHomologicalComplex _).map g))
      infer_instance)
  exact Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso _ _)
    (DerivedCategory.Q ⋙ T.functor) (DerivedCategory.Q ⋙ G.mapDerivedCategory) _ _
    (asIso T.comparison ≪≫ G.mapDerivedCategoryFactors.symm)

def residueLevelHomologyIso (P : DerivedCategory (ModuleCat.{1} ℤ_[ℓ])) (i : ℤ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{1} (κ₀)) i).obj
      ((totalDerivedExtensionScalars.{0,0,1} (IsLocalRing.residue ℤ_[ℓ])).functor.obj P) ≅
    (ModuleCat.extendScalars.{0,0,1} (residueLevelRingIso ℓ).symm.toRingHom).obj
      ((DerivedCategory.homologyFunctor (ModuleCat.{1} (R₀)) i).obj
        ((totalDerivedExtensionScalars.{0,0,1} (r)).functor.obj P)) := by
  let e := (residueLevelRingIso ℓ).symm
  let G := ModuleCat.extendScalars.{0,0,1} e.toRingHom
  let T := (totalDerivedExtensionScalars.{0,0,1} (r)).functor
  have : PreservesFiniteLimits G := extendScalars_preservesFiniteLimits_of_flat' _ (RingHom.Flat.of_bijective e.bijective)
  let cohom := DerivedCategory.homologyFunctor (ModuleCat.{1} (κ₀)) i
  rw [←residueLevelRingIso_comp ℓ]
  exact cohom.mapIso (((totalDerivedExtensionScalarsComp.{0,1} (r) e.toRingHom).app P).symm ≪≫
    (exactDerivedIso e.toRingHom).app (T.obj P)) ≪≫ (G.mapDerivedCategoryHomologyIso i).app (T.obj P)

open Stacks.InverseSystem
/-- One perfect integral complex simultaneously realizes the bottom level
and the inverse limits of the cohomology modules in every degree. -/
theorem integralModelOfPerfectTower (T : PerfectTower.{1} ℓ) :
    ∃ P : DerivedCategory (ModuleCat.{1} ℤ_[ℓ]), StacksDraft.PseudoCoherence.IsPseudoCoherent P ∧
      Nonempty ((totalDerivedExtensionScalars.{0,0,1} (r)).functor.obj P ≅ T.obj 0) ∧
      ∀ j : ℤ, Nonempty ((DerivedCategory.homologyFunctor (ModuleCat.{1} ℤ_[ℓ]) j).obj P ≅
        ModuleCat.of ℤ_[ℓ] (limitCohomology T j)) := by
  let exactLim := moduleCat_hasExactLimitsOfShape_discrete.{1,0} ℤ_[ℓ] ℕ
  let products : HasProductsOfShape ℕ (ModuleCat.{1} ℤ_[ℓ]) := ModuleCat.hasLimitsOfShape
  let dProd := @Stacks.DerivedProducts.hasProductsOfShape_derivedCategory.{0,2,1,2}
    (ModuleCat.{1} ℤ_[ℓ]) _ _ _ ℕ products exactLim
  obtain ⟨P,p,_,hp,b,_,iso⟩ := exists_perfect_limit_with_homology.{1} T
  let D₀ := totalDerivedExtensionScalars.{0,0,1} (r)
  let adj := @derivedExtensionScalarsAdjunction.{0,0,1} _ _ _ _ (r) _ _ D₀.functor D₀.comparison D₀.isLeftDerived
  let g := (adj.homEquiv P (T.obj 0)).symm (p ≫ Pi.π (restrictedTowerObj T) 0)
  have : IsIso g := b 0
  exact ⟨P,StacksDraft.Perfect.isPseudoCoherent_of_isPerfect.{0,1} P hp,⟨asIso g⟩,fun j ↦ ⟨(iso j).choose⟩⟩

local notation "E₀" => ModuleCat.extendScalars.{0,0,1} (residueLevelRingIso ℓ).symm.toRingHom

theorem integralTowerMiddleIso (T : PerfectTower.{1} ℓ) (i : ℤ)
    (lo : IsZero (levelCohomology T (i-1) 0)) (hi : IsZero (levelCohomology T (i+1) 0)) :
    Nonempty (ModuleCat.of ℤ_[ℓ] (limitCohomology T i) ≅
      ModuleCat.of ℤ_[ℓ] (ULift.{1} (Fin (Module.finrank (κ₀) ((E₀).obj (levelCohomology T i 0))) → ℤ_[ℓ]))) := by
  obtain ⟨P,perf,⟨bottom⟩,integral⟩ := integralModelOfPerfectTower ℓ T
  let cmp (j : ℤ) := residueLevelHomologyIso ℓ P j ≪≫ (E₀).mapIso ((DerivedCategory.homologyFunctor _ j).mapIso bottom)
  obtain ⟨e⟩ := integralMiddleOfResidueNeighbours P perf i
    (((E₀).map_isZero lo).of_iso (cmp (i-1))) (((E₀).map_isZero hi).of_iso (cmp (i+1)))
  have rankEq := (cmp i).toLinearEquiv.finrank_eq
  rw [rankEq] at e
  exact ⟨(integral i).some.symm ≪≫ e⟩

/-- An isomorphism in a single degree of the residue fibre determines
the integral comparison when the two adjacent groups vanish on both sides. -/
theorem integralTowerComparison (T U : PerfectTower.{1} ℓ) (i : ℤ)
    (left : IsZero (levelCohomology T (i-1) 0)) (right : IsZero (levelCohomology T (i+1) 0))
    (left' : IsZero (levelCohomology U (i-1) 0)) (right' : IsZero (levelCohomology U (i+1) 0))
    (mid : levelCohomology T i 0 ≅ levelCohomology U i 0) :
    Nonempty (ModuleCat.of ℤ_[ℓ] (limitCohomology T i) ≅ ModuleCat.of ℤ_[ℓ] (limitCohomology U i)) := by
  obtain ⟨a⟩ := integralTowerMiddleIso ℓ T i left right
  obtain ⟨b⟩ := integralTowerMiddleIso ℓ U i left' right'
  rw [((E₀).mapIso mid).toLinearEquiv.finrank_eq] at a
  exact ⟨a ≪≫ b.symm⟩

end DimensionGrowth.WeilDeformation
