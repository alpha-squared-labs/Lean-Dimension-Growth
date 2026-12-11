/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Frobenius.DeligneFrobeniusCancellation

/-! Finite-dimensional cohomology in the Stacks coefficient universe gives
the same characteristic polynomial in the project's small complex coordinates.
Intertwining maps and their exactness are preserved. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.Deligne
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
universe v
namespace FrobeniusModule
variable {A B C : ModuleCat.{v} ℂ} [Module.Finite ℂ A] [Module.Finite ℂ B] [Module.Finite ℂ C]
local notation "basis" V:arg => (Module.finBasis ℂ V).equivFun

def ofFiniteCoordinates (F : A ⟶ A) : FrobeniusModule where
  space := ModuleCat.of ℂ (Fin (Module.finrank ℂ A) → ℂ)
  finite := inferInstance
  frobenius := (basis A).conj F.hom

theorem ofFiniteCoordinates_spectrum (F : A ⟶ A) : (ofFiniteCoordinates F).spectrum = F.hom.charpoly.roots :=
  congrArg Polynomial.roots ((basis A).charpoly_conj F.hom)

def finiteCoordinateMap {F : A ⟶ A} {G : B ⟶ B} (u : A ⟶ B) (comm : F ≫ u = u ≫ G) :
    (ofFiniteCoordinates F).Map (ofFiniteCoordinates G) where
  hom := (basis B).toLinearMap ∘ₗ u.hom ∘ₗ (basis A).symm.toLinearMap
  commute x := by
    change (basis B) (u ((basis A).symm ((basis A).conj F.hom x))) =
      (basis B).conj G.hom ((basis B) (u ((basis A).symm x)))
    have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom comm) ((basis A).symm x)
    simp only [ModuleCat.hom_comp,LinearMap.comp_apply] at h
    simpa only [LinearEquiv.conj_apply,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply] using congrArg (basis B) h

theorem finiteCoordinateMap_exact {F : A ⟶ A} {G : B ⟶ B} {H : C ⟶ C} (u : A ⟶ B) (w : B ⟶ C)
    (hu : F ≫ u = u ≫ G) (hw : G ≫ w = w ≫ H) (ex : Function.Exact u w) :
    (finiteCoordinateMap u hu).hom.range = (finiteCoordinateMap w hw).hom.ker := by
  apply Eq.symm
  apply LinearMap.exact_iff.mp
  intro x
  change (basis C) (w ((basis B).symm x)) = 0 ↔ ∃ y, (basis B) (u ((basis A).symm y)) = x
  rw [map_eq_zero_iff _ (basis C).injective,ex]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨(basis A) a,by rw [LinearEquiv.symm_apply_apply,ha,LinearEquiv.apply_symm_apply]⟩
  · rintro ⟨y,hy⟩
    exact ⟨(basis A).symm y,(basis B).injective (hy.trans ((basis B).apply_symm_apply x).symm)⟩

end FrobeniusModule
end DimensionGrowth.Deligne
