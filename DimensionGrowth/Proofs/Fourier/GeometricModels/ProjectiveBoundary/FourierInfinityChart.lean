/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.RingTheory.AdjoinRoot
public import StacksFrontier.AlgebraicGeometry.Morphisms.UniversalHomeomorphism.Defs.Integral
import Mathlib.Algebra.CharP.Reduced

/-! The inseparable factor on the nonzero-frequency chart at infinity in
Katz–Laumon, *Transformation de Fourier et majoration de sommes
exponentielles*, proof of Theorem 2.4.1, pp. 158–159. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory Polynomial
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {A : Type} [CommRing A] (p : ℕ) [Fact p.Prime] [CharP A p] (e : ℕ)

local notation "q" => p ^ e
local notation "P" a => (X ^ (q) - C a : Polynomial A)

/-- On any affine chart in characteristic p, adjoining a q-th root is a
universal homeomorphism, including after arbitrary further base change. -/
theorem infinityRoot_universalHomeomorphism (a : A) :
    UniversalHomeomorphism (Spec.algebraMap A (AdjoinRoot (P a))) := by
  have : Nontrivial A := CharP.nontrivial_of_char_ne_one (Fact.out : p.Prime).ne_one
  let T := AdjoinRoot (P a)
  let f := Scheme.Spec.map (CommRingCat.ofHom (algebraMap A T)).op
  have pos : 0 < q := pow_pos (Fact.out : p.Prime).pos _
  have mon := monic_X_pow_sub_C a pos.ne'
  have : Module.Finite A T := mon.finite_adjoinRoot
  have : FaithfulSMul A T := AdjoinRoot.faithfulSMul_of_monic_of_degree_pos mon (by
    rw [degree_X_pow_sub_C pos]; exact_mod_cast pos)
  have eqn : AdjoinRoot.root (P a) ^ q = algebraMap A T a := by
    apply sub_eq_zero.mp
    change (AdjoinRoot.mk (P a)) X ^ q - (AdjoinRoot.mk (P a)) (C a) = 0
    rw [← map_pow, ← map_sub]
    exact AdjoinRoot.mk_self
  apply (universalHomeomorphism_iff_integral_universallyInjective_surjective f).2
  refine ⟨IsIntegralHom.SpecMap_iff.mpr (algebraMap_isIntegral_iff.mpr inferInstance), ?_,
    ⟨Algebra.IsIntegral.comap_surjective A T⟩⟩
  apply ((tfae_universallyInjective f).out 2 1).mp
  intro K _ g h gh
  obtain ⟨α,rfl⟩ := Scheme.Spec.map_surjective g
  obtain ⟨β,rfl⟩ := Scheme.Spec.map_surjective h
  have base : α.unop.hom.comp (algebraMap A T) = β.unop.hom.comp (algebraMap A T) := by
    have w : α ≫ (CommRingCat.ofHom (algebraMap A T)).op = β ≫ (CommRingCat.ofHom (algebraMap A T)).op :=
      Scheme.Spec.map_injective (by simpa only [Scheme.Spec.map_comp] using gh)
    exact congrArg (fun s => s.unop.hom) w
  have hpK : (p : K) = 0 := by
    simpa only [map_natCast, map_zero] using congrArg (α.unop.hom.comp (algebraMap A T)) (CharP.cast_eq_zero A p)
  have : CharP K p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 hpK
  have equal : α.unop.hom = β.unop.hom := by
    apply AdjoinRoot.ringHom_ext base
    apply iterateFrobenius_inj K p e
    change (α.unop.hom _) ^ q = (β.unop.hom _) ^ q
    rw [← map_pow, ← map_pow, eqn]
    exact DFunLike.congr_fun base a
  exact congrArg Scheme.Spec.map (congrArg Quiver.Hom.op (CommRingCat.hom_ext equal))

/-- Reciprocal coordinates on the compactified Artin–Schreier cover over
a nonzero frequency. Here ξ = 1/x and t = 1/T in the original coordinates. -/
@[ext] structure InfinityCoverPoint (A : Type) [CommRing A] (n : ℕ) (ξ : A) where
  t : A
  y : Aˣ
  equation : ξ * (1 - t^(n-1)) = t^n * y

/-- On the compactified chart the denominator in the change of variables
is automatically a unit, over arbitrary test rings. -/
theorem infinityDenominator_unit {n : ℕ} (hn : 2 ≤ n) {ξ : A} (v : InfinityCoverPoint A n ξ) :
    IsUnit (1-v.t^(n-1)) := by
  let d := 1-v.t^(n-1)
  have root : v.t^n = d * (ξ * ↑(v.y⁻¹)) := by
    calc
      v.t^n = (v.t^n * (v.y : A)) * ↑(v.y⁻¹) := by simp [mul_assoc]
      _ = d * (ξ * ↑(v.y⁻¹)) := by rw [← v.equation]; dsimp [d]; ring
  have powers : v.t^(n-1) * v.t^(n-1) = v.t^n * v.t^(n-2) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  apply isUnit_iff_dvd_one.2
  refine ⟨1 + v.t^(n-1) + (ξ * ↑(v.y⁻¹)) * v.t^(n-2), ?_⟩
  change 1 = d * _
  calc
    1 = d * (1+v.t^(n-1)) + v.t^(n-1) * v.t^(n-1) := by dsimp [d]; ring
    _ = _ := by rw [powers,root]; ring

/-- Points on the q-th root cover of the smooth chart with coordinates
(s,z), z invertible, ξ = s z and 1-s^(q-1) invertible. -/
@[ext] structure InfinityRootPoint (A : Type) [CommRing A] (n : ℕ) (ξ : A) where
  t : A
  z : Aˣ
  equation : ξ = t^n * z
  openUnit : IsUnit (1 - (t^n)^(n-1))

private theorem denominator_pow (t : A) :
    (1-t^((q)-1))^(q) = 1-(t^(q))^((q)-1) := by
  rw [sub_pow_char_pow, one_pow, ← pow_mul, ← pow_mul, Nat.mul_comm]

/-- Katz–Laumon's change of variables on the full reciprocal chart, over
every test ring of characteristic p. The inverse replaces z by y = z(1-t^(q-1)). -/
def infinityChartEquiv (hq : 2 ≤ q) (ξ : A) :
    InfinityCoverPoint A (q) ξ ≃ InfinityRootPoint A (q) ξ where
  toFun v :=
    let h := infinityDenominator_unit hq v
    { t := v.t
      z := v.y * h.unit⁻¹
      equation := by
        change ξ = v.t^(q) * ((v.y : A) * ↑(h.unit⁻¹))
        have cancel : (1-v.t^((q)-1)) * ↑(h.unit⁻¹) = 1 := by
          simpa only [h.unit_spec] using h.unit.mul_inv
        rw [← mul_assoc, ← v.equation, mul_assoc, cancel, mul_one]
      openUnit := (denominator_pow p e v.t) ▸ h.pow (q) }
  invFun v :=
    let h := (isUnit_pow_iff (by omega : q ≠ 0)).1 ((denominator_pow p e v.t) ▸ v.openUnit :
      IsUnit ((1-v.t^((q)-1))^(q)))
    { t := v.t
      y := v.z * h.unit
      equation := by
        calc
          _ = (v.t^(q) * (v.z : A)) * (1-v.t^((q)-1)) := congrArg (· * _) v.equation
          _ = _ := by rw [Units.val_mul, h.unit_spec, mul_assoc] }
  left_inv v := by ext <;> simp [mul_assoc]
  right_inv v := by ext <;> simp [mul_assoc]

@[simp] theorem infinityChartEquiv_symm_t (hq : 2 ≤ p^e) (ξ : A) (v : InfinityRootPoint A (p^e) ξ) :
    ((infinityChartEquiv p e hq ξ).symm v).t = v.t := by rfl

@[simp] theorem infinityChartEquiv_symm_y (hq : 2 ≤ p^e) (ξ : A) (v : InfinityRootPoint A (p^e) ξ) :
    (((infinityChartEquiv p e hq ξ).symm v).y : A) = (v.z:A) * (1-v.t^(p^e-1)) := by
  simp only [infinityChartEquiv,Equiv.symm_mk,Equiv.coe_fn_mk,Units.val_mul,IsUnit.unit_spec]

end DimensionGrowth.Fourier
