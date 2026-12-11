/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Cohomology.MarmonArithmeticTrace
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Dual.BaseChange

/-! Tate groups, Frobenius pairings and the characteristic polynomial
can all be compared on the rational groups before choosing complex
coordinates for the point estimate. -/

@[expose] public noncomputable section
open CategoryTheory Module
open scoped TensorProduct
namespace DimensionGrowth.Marmon
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "K" => ℚ_[2]
variable (ι : K →+* ℂ) {V W : ModuleCat.{1} K} [Module.Finite K V] [Module.Finite K W]

/-- Complexification preserves the rational characteristic polynomial
through the same embedding used in the numerical trace estimate. -/
theorem complexFrobenius_charpoly (F : V ⟶ V) :
    (complexFrobenius ι F).charpoly = F.hom.charpoly.map ι := by
  have := Module.Finite.equiv (complexCoordinatesEquiv ι V)
  rw [complexFrobenius, LinearEquiv.charpoly_conj]
  let := ι.toAlgebra
  exact F.hom.charpoly_baseChange ℂ

theorem complexCoordinates_finrank (V : ModuleCat.{1} K) [Module.Finite K V] :
    finrank ℂ (complexCoordinates ι V) = finrank K V := by
  rw [(complexCoordinatesEquiv ι V).finrank_eq]
  let := ι.toAlgebra
  exact Module.finrank_baseChange ..

theorem complexFrobenius_scalar (F : V ⟶ V) (c : K) (h : F.hom = c • 1) :
    complexFrobenius ι F = ι c • 1 := by
  let := ι.toAlgebra
  have mapped : ((ModuleCat.extendScalars.{0,0,1} ι).map F).hom = ι c • 1 := by
    change F.hom.baseChange ℂ = _
    rw [h, LinearMap.baseChange_smul, LinearMap.baseChange_one]
    apply LinearMap.ext
    intro x
    exact (IsScalarTower.algebraMap_smul ℂ c x).symm
  rw [complexFrobenius, mapped]
  ext x
  simp [LinearEquiv.conj_apply]

/-- The rational Tate lines and zero groups below the middle supply
the corresponding complex Tate groups. -/
theorem tateDegree_of_rational (q i : ℕ) (F : V ⟶ V)
    (h : if i % 2 = 0 then finrank K V = 1 ∧ F.hom = (q : K)^(i/2) • 1
      else Subsingleton V) : TateDegree q i (complexFrobenius ι F) := by
  unfold TateDegree
  by_cases even : i % 2 = 0 <;> simp only [even,ite_true,ite_false] at h ⊢
  · exact ⟨(complexCoordinates_finrank ι V).trans h.1, by
      simpa only [map_pow,map_natCast] using complexFrobenius_scalar ι F _ h.2⟩
  · have := h
    exact Module.finrank_zero_iff.mp ((complexCoordinates_finrank ι V).trans
      (Module.finrank_zero_of_subsingleton (M := V)))

omit [Module.Finite K W] in
private theorem tensorFrobeniusPair {L : Type} [Field L] [Algebra K L] (G : Module.End K W) (F : Module.End K V)
    (D : W ≃ₗ[K] Dual K V) (c : K) (h : ∀ x y, D (G x) (F y) = c * D x y) :
    ∃ e : (L ⊗[K] W) ≃ₗ[L] Dual L (L ⊗[K] V),
      ∀ x y, e (G.baseChange L x) (F.baseChange L y) = algebraMap K L c * e x y := by
  let b := TensorProduct.isBaseChange K V L
  let e := (D.baseChange K L _ _).trans b.toDualBaseChange
  have pure (x : W) (y : V) :
      e (1 ⊗ₜ[K] x) (1 ⊗ₜ[K] y) = algebraMap K L (D x y) := by
    change b.toDualBaseChange (1 ⊗ₜ[K] D x) ((TensorProduct.mk K L V 1) y) = _
    simpa only [one_mul] using b.toDualBaseChange_tmul 1 (D x) y
  refine ⟨e,fun x ↦ ?_⟩
  induction x using (TensorProduct.isBaseChange K W L).inductionOn with
  | tmul x =>
    intro y
    induction y using b.inductionOn with
    | tmul y =>
      change e (1 ⊗ₜ[K] G x) (1 ⊗ₜ[K] F y) = algebraMap K L c * e (1 ⊗ₜ[K] x) (1 ⊗ₜ[K] y)
      rw [pure,pure,h,map_mul]
    | smul a y hy => simp only [map_smul,smul_eq_mul,hy, mul_left_comm]
    | add x y hx hy => simp only [map_add,hx,hy,mul_add]
  | smul a x hx =>
    intro y
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,hx, mul_left_comm]
  | add x y hx hy =>
    intro z
    simp only [map_add,LinearMap.add_apply,hx,hy,mul_add]

/-- A rational perfect pairing and its Frobenius multiplier give a
perfect pairing with that multiplier on the actual complex coordinates. -/
theorem complexFrobenius_pairing (G : W ⟶ W) (F : V ⟶ V) (D : W ≃ₗ[K] Dual K V)
    (c : K) (pair : ∀ x y, D (G.hom x) (F.hom y) = c * D x y) :
    ∃ e : complexCoordinates ι W ≃ₗ[ℂ] Dual ℂ (complexCoordinates ι V),
      ∀ x y, e (complexFrobenius ι G x) (complexFrobenius ι F y) = ι c * e x y := by
  let := ι.toAlgebra
  obtain ⟨h,hpair⟩ := tensorFrobeniusPair (L := ℂ) G.hom F.hom D c pair
  let w := complexCoordinatesEquiv ι W
  let v := complexCoordinatesEquiv ι V
  refine ⟨(w.trans h).trans (Module.Dual.congr v.symm),fun x y ↦ ?_⟩
  change h (w (w.symm (G.hom.baseChange ℂ (w x)))) (v (v.symm (F.hom.baseChange ℂ (v y)))) =
    ι c * h (w x) (v y)
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  exact hpair (w x) (v y)

end DimensionGrowth.Marmon
