/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiCompactRestrictionStrict
public import StacksFrontier.CategoryTheory.Abelian.TowerStableImageIsogeny
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! A surjection at every finite coefficient level implies a surjection
between rational compact cohomology groups. Long exact coefficient sequences
supply the strict stable images and uniform annihilators of their cokernels. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.LAdicTower Opposite
open scoped TensorProduct
namespace DimensionGrowth.BettiPhaseGraph
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

universe u
local notation "padic" => ℤ_[2]
local notation "rat" => ℚ_[2]
variable (T S : ℕᵒᵖ ⥤ ModuleCat.{u} ℤ_[2]) (D : LESData T S 2)
  [IsNoetherianObject (towerObj S 0)]
local notation "ann" T:arg => ∀ n, 2^(n+1) • 𝟙 (towerObj T n) = 0

private theorem strictImage (h : ann T) : IsStrict D.stableImageTower 2 :=
  IsStrict.of_isCokernel (D.stableImage_annihilated h) (D.stableImageTransition_isCokernel h)

private theorem limitStableIso : IsIso (limMap D.stableImageι) :=
  isIso_limMap_of_proInverse D.stableImageι (fun n ↦ n + D.shift + 1) (fun n ↦ by omega)
    (fun _ _ h ↦ by dsimp; omega) D.stableImageRetraction (fun _ _ h ↦ D.towerMap_stableImageRetraction h)
    D.stableImageRetraction_ι D.stableImageι_stableImageRetraction

private theorem rational_surjectiveMultiple {A E : ModuleCat.{u} ℤ_[2]} (t : A ⟶ E) (m : ℕ) (hm : 0 < m)
    (lift : ∀ y, ∃ x, t x = m • y) :
    Function.Surjective ((ModuleCat.extendScalars.{0,0,u} (algebraMap padic rat)).map t) := by
  change Function.Surjective (t.hom.baseChange rat)
  intro y
  induction y using TensorProduct.inductionOn with
  | add y z hy hz =>
    obtain ⟨x,rfl⟩ := hy
    obtain ⟨w,rfl⟩ := hz
    exact ⟨x+w,map_add _ _ _⟩
  | tmul a z =>
    obtain ⟨x,hx⟩ := lift z
    refine ⟨(a/(m:rat)) ⊗ₜ[padic] x,?_⟩
    change (a/(m:rat)) ⊗ₜ[padic] t x = a ⊗ₜ[padic] z
    rw [hx, TensorProduct.tmul_smul,TensorProduct.smul_tmul']
    congr 1
    simpa only [nsmul_eq_mul, mul_comm (m:rat)] using div_mul_cancel₀ a (show (m:rat) ≠ 0 by exact_mod_cast hm.ne')

variable (U V : ℕᵒᵖ ⥤ ModuleCat.{u} ℤ_[2]) (E : LESData U V 2)
  [IsNoetherianObject (towerObj V 0)]

include D E in
/-- The finite-level surjections may be chosen independently. -/
theorem rationalCompactSurjection_of_levels [∀ i, Finite (T.obj i)] [∀ i, Finite (U.obj i)]
    (hT : ann T) (hS : ann S) (hU : ann U) (hV : ann V)
    (surj : ∀ n, ∃ t : towerObj T n ⟶ towerObj U n, Function.Surjective t) :
    ∃ t : (ModuleCat.extendScalars.{0,0,u} (algebraMap padic rat)).obj (limit T) ⟶
      (ModuleCat.extendScalars.{0,0,u} (algebraMap padic rat)).obj (limit U), Function.Surjective t := by
  let P := D.stableImageTower
  let Q := E.stableImageTower
  have (i : ℕᵒᵖ) : Finite (P.obj i) := Finite.of_injective (D.stableImageι.app (op i.unop)) ((ModuleCat.mono_iff_injective _).mp inferInstance)
  have (i : ℕᵒᵖ) : Finite (Q.obj i) := Finite.of_injective (E.stableImageι.app (op i.unop)) ((ModuleCat.mono_iff_injective _).mp inferInstance)
  let m := 2^(D.shift+1) * 2^(E.shift+1)
  have good (n : ℕ) : ∃ f : towerObj P n ⟶ towerObj Q n, ∀ y, ∃ x, f x = m • y := by
    obtain ⟨s,hs⟩ := surj n
    refine ⟨D.stableImageι.app (op n) ≫ s ≫ E.stableImageIsogenyApp hV n,fun y ↦ ?_⟩
    obtain ⟨z,hz⟩ := hs (E.stableImageι.app (op n) y)
    refine ⟨D.stableImageIsogenyApp hS n z,?_⟩
    have h₁ := ConcreteCategory.congr_hom (D.stableImageIsogenyApp_ι hS n) z
    have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (E.ι_stableImageIsogeny hV) (op n)) y
    change D.stableImageι.app (op n) (D.stableImageIsogenyApp hS n z) = 2^(D.shift+1) • z at h₁
    change E.stableImageIsogenyApp hV n (E.stableImageι.app (op n) y) = 2^(E.shift+1) • y at h₂
    change E.stableImageIsogenyApp hV n (s (D.stableImageι.app (op n) _)) = _
    rw [h₁,map_nsmul,hz,map_nsmul,h₂,mul_smul]
  obtain ⟨f,hf⟩ := strictTowerMap_of_levels P Q (strictImage T S D hT) (strictImage U V E hU) m good
  have onto := rational_surjectiveMultiple (lim.map f) m (by dsimp [m]; positivity)
    (limitMap_surjectiveMultiple P Q m f hf)
  let F := ModuleCat.extendScalars.{0,0,u} (algebraMap padic rat)
  have := limitStableIso T S D
  have := limitStableIso U V E
  let a := F.mapIso (asIso (limMap D.stableImageι))
  let b := F.mapIso (asIso (limMap E.stableImageι))
  exact ⟨a.inv ≫ F.map (lim.map f) ≫ b.hom, b.toLinearEquiv.surjective.comp
    (onto.comp a.symm.toLinearEquiv.surjective)⟩

end DimensionGrowth.BettiPhaseGraph
