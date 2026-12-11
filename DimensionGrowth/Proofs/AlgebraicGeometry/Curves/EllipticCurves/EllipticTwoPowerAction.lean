/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.GroupTheory.Perm.Finite
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-! The geometric action on the two-power torsion tower. An
automorphism acts on each doubling fibre by permuting at most four
points, so its 24^n-th power fixes every point of order dividing 2^n. -/

@[expose] public noncomputable section
open scoped Classical WeierstrassCurve
namespace DimensionGrowth.EllipticArtinSchreier
open WeierstrassCurve.Affine.Point

theorem elliptic_twoTorsion_finite {K : Type*} [Field K] [DecidableEq K] (W : WeierstrassCurve K) (two : (2:K)≠0) :
    let T := {z : W.toAffine.Point // (2:ℕ) • z=0}
    Finite T ∧ Nat.card T≤4 := by
  intro T
  let F := W.twoTorsionPolynomial.toPoly
  have deg : F.natDegree=3 := W.twoTorsionPolynomial.natDegree_of_a_ne_zero
    (show (4:K)≠0 by rw [show (4:K)=2*2 by norm_num1];exact mul_ne_zero two two)
  have nf : F≠0 := fun h ↦ by rw [h,Polynomial.natDegree_zero] at deg;contradiction
  let S := F.roots.toFinset
  have roots : S.card≤3 := (Multiset.toFinset_card_le _).trans (F.card_roots'.trans deg.le)
  let record : T → Option S := fun P ↦ match P with
    | ⟨.zero,_⟩ => none
    | ⟨.some x _ h,van⟩ => some ⟨x,Multiset.mem_toFinset.mpr <| (Polynomial.mem_roots nf).mpr <|
        isRoot_twoTorsionPolynomial_of_add_self h (by simpa only [two_nsmul] using van)⟩
  have unique {x y : K} (h : W.toAffine.Nonsingular x y) (tor : (2:ℕ) • (some x y h)=0) :
      2*y= -W.a₁*x-W.a₃ := by
    have same : y=W.toAffine.negY x y := by
      by_contra ne
      rw [two_nsmul,add_self_of_Y_ne ne] at tor
      exact some_ne_zero _ tor
    unfold WeierstrassCurve.Affine.negY at same
    linear_combination same
  have inj : Function.Injective record := by
    rintro ⟨a,pa⟩ ⟨b,pb⟩ h
    cases a with
    | zero => cases b <;> first | rfl | contradiction
    | some x y ha =>
      cases b with
      | zero => contradiction
      | some u v hb =>
        have eq : x=u := congrArg Subtype.val (Option.some.inj h)
        subst u
        have same := mul_left_cancel₀ two ((unique ha pa).trans (unique hb pb).symm)
        subst v
        rfl
  let : Finite T := Finite.of_injective record inj
  refine ⟨inferInstance,(Nat.card_le_card_of_injective record inj).trans ?_⟩
  simpa only [Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_coe] using Nat.add_le_add_right roots 1

theorem powerFixes_torsionLevel {A : Type*} [AddCommGroup A]
    (finite : Finite {z : A // (2:ℕ) • z=0}) (small : Nat.card {z : A // (2:ℕ) • z=0}≤4)
    (σ : Equiv.Perm A) (zero : σ 0=0) (doubling : ∀ z : A,σ ((2:ℕ) • z)=(2:ℕ) • σ z)
    (n : ℕ) (x : A) (hx : (2^n:ℕ) • x=0) : (σ^(24^n)) x=x := by
  have compatible (j : ℕ) (z : A) : (σ^j) ((2:ℕ) • z)=(2:ℕ) • (σ^j) z := by
    induction j with
    | zero => rfl
    | succ j hj => rw [pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,hj,doubling]
  induction n generalizing x with
  | zero => simp only [pow_zero,one_smul] at hx;subst x;simpa using zero
  | succ n ih =>
    let τ := σ^(24^n)
    let y := (2:ℕ) • x
    have fix : τ y=y := ih y (by simpa only [y,←mul_smul,pow_succ] using hx)
    let T := {z : A // (2:ℕ) • z=y}
    let e : T ≃ {z : A // (2:ℕ) • z=0} := {
      toFun z := ⟨z.val-x,by rw [nsmul_sub,z.property,sub_self]⟩
      invFun z := ⟨z.val+x,by rw [nsmul_add,z.property,zero_add]⟩
      left_inv z := Subtype.ext (by apply sub_add_cancel)
      right_inv z := Subtype.ext (by apply add_sub_cancel_right) }
    let := Fintype.ofFinite {z : A // (2:ℕ) • z=0}
    let : Fintype T := Fintype.ofEquiv _ e.symm
    have bound : Fintype.card T≤4 := by rw [←Nat.card_eq_fintype_card,Nat.card_congr e];exact small
    let π : Equiv.Perm T := τ.subtypeEquiv fun z ↦ by
      change (2:ℕ) • z=y ↔ (2:ℕ) • τ z=y
      rw [←compatible]
      exact ⟨fun h ↦ (congrArg τ h).trans fix,fun h ↦ τ.injective (h.trans fix.symm)⟩
    have powers (j : ℕ) (z : T) : ((π^j) z).val=(τ^j) z.val := by
      induction j with
      | zero => rfl
      | succ j hj =>
        rw [pow_succ',pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply]
        exact congrArg τ hj
    have order : orderOf π∣24 := (orderOf_dvd_card).trans (by
      rw [Fintype.card_perm];exact Nat.factorial_dvd_factorial bound)
    have id := (orderOf_dvd_iff_pow_eq_one.mp order)
    have good := powers 24 (⟨x,rfl⟩ : T)
    rw [id] at good
    change (σ^(24^n*24)) x=x
    rw [pow_mul]
    exact good.symm

end DimensionGrowth.EllipticArtinSchreier
