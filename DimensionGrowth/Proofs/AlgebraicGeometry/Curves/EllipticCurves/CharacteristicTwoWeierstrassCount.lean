/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.EllipticCurves.WeierstrassFrobeniusFunctions
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.EllipticCurves.WeierstrassRationalZeros
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.GenericHyperplaneBertini
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-! Split the finite-field Frobenius into two powers of two of comparable
size. A relation among low-pole-order functions gives a nonzero function
vanishing at every rational point. This gives a uniform one-sided estimate
for all Weierstrass equations, without an isogeny-degree formula. -/

public noncomputable section
open Polynomial WeierstrassCurve
open scoped Classical
namespace DimensionGrowth
namespace WeierstrassPole

private theorem coefficientBudget (r s : ℕ) (hr : 8≤r) (hs : s≤2*r) :
    let a := s/2+10; let b := r/2-1
    2*((2*a+1+s*(2*b+1))/2+1) < (b*2)*(a*2) ∧ 2*b+1 < r ∧
      r*(2*a+1)+(2*b+1) ≤ r*s+22*r := by
  intro a b
  have upperA : 2*a+1 ≤ s+21 := by dsimp only [a]; omega
  have upperB : 2*b+1+1 ≤ r := by dsimp only [b]; omega
  have lowerA : s+19 ≤ a*2 := by dsimp only [a]; omega
  have lowerB : r ≤ b*2+3 := by dsimp only [b]; omega
  refine ⟨?_,by omega,?_⟩
  · have room1 := Nat.mul_le_mul_left s upperB
    have cap : 2*((2*a+1+s*(2*b+1))/2+1) ≤ r*s+23 := by
      nlinarith [Nat.div_mul_le_self (2*a+1+s*(2*b+1)) 2]
    have room2 := Nat.mul_le_mul_left (b*2) lowerA
    have room3 := Nat.mul_le_mul_right (s+19) lowerB
    nlinarith only [cap, room2, room3, hr, hs]
  · nlinarith only [Nat.mul_le_mul_left r upperA,upperB]

private theorem dyadicFactors (m : ℕ) (hl : 64 ≤ 2^m) :
    let r := 2^(m/2); let s := 2^(m-m/2)
    8≤r ∧ r≤s ∧ s≤2*r ∧ r*s=2^m := by
  intro r s
  have six : 6≤m := by
    by_contra! h
    have small := Nat.pow_le_pow_right (by decide : 0<2) (show m≤5 by omega)
    omega
  refine ⟨Nat.pow_le_pow_right (by decide : 0<2) (show 3≤m/2 by omega),
    Nat.pow_le_pow_right (by decide : 0<2) (by omega),?_,?_⟩
  · have h := Nat.pow_le_pow_right (by decide : 0<2) (show m-m/2 ≤ m/2+1 by omega)
    simpa [r,s,pow_succ,Nat.mul_comm] using h
  · dsimp only [r,s]
    rw [←pow_add,show m/2+(m-m/2)=m by omega]


/-- Over `𝔽_{2ᵐ}`, the split Frobenius construction bounds the number of
affine rational points uniformly, also for singular models. -/
theorem characteristicTwo_rationalPoint_card {k : Type*} [Field k] [Fintype k]
    (W : WeierstrassCurve.Affine k) (char : ringChar k = 2) (large : 64 ≤ Fintype.card k) :
    Nat.card (RationalPoint W) ≤ Fintype.card k + 22*(Fintype.card k).sqrt := by
  have : CharP k 2 := ringChar.of_eq char
  obtain ⟨n,_,card⟩ := FiniteField.card k 2
  let m : ℕ := n
  let r := 2^(m/2)
  let s := 2^(m-m/2)
  obtain ⟨hr,hrs,hs,product⟩ := dyadicFactors m (card ▸ large)
  let a := s/2+10
  let b := r/2-1
  obtain ⟨room,weights,budget⟩ := coefficientBudget r s hr hs
  obtain ⟨U,nonzero,orders,relation⟩ := exists_frobenius_relation W a b s room
  let G := ∑ j, U j ^ r * monomial W b j
  have sizeG : order W G ≤ r*(2*a+1)+(2*b+1) :=
    order_sum_le W _ _ _ fun j _ ↦ (order_mul_le ..).trans (Nat.add_le_add
      (by rw [order_pow]; exact Nat.mul_le_mul_left r (orders j))
      ((monomial_order W b j).le.trans (monomialOrder_le j)))
  have sr : s*r = Fintype.card k := (Nat.mul_comm ..).trans (product.trans card.symm)
  have count := rationalPoint_card_le_order W G (frobenius_sum_ne W b r weights U nonzero) (by
    intro p
    have ev := congrArg (pointEval W p) relation
    rw [map_sum,map_zero] at ev
    have h := congrArg (fun z : k ↦ z^r) ev
    change (∑ j, pointEval W p (U j * monomial W b j ^ s)) ^ 2^(m/2) = 0^r at h
    rw [sum_pow_char_pow,zero_pow (by dsimp only [r]; positivity : r≠0)] at h
    change (∑ j, (pointEval W p (U j * monomial W b j ^ s)) ^ r) = 0 at h
    simpa only [G,map_sum,map_mul,map_pow,mul_pow,←pow_mul,sr,FiniteField.pow_card] using h)
  have square : r^2 ≤ Fintype.card k := by
    rw [sq,←sr,Nat.mul_comm s r]
    exact Nat.mul_le_mul_left r hrs
  exact (count.trans (sizeG.trans budget)).trans (Nat.add_le_add
    (product.trans card.symm).le (Nat.mul_le_mul_left 22 (Nat.le_sqrt'.mpr square)))

end WeierstrassPole

/-- The characteristic-two Weierstrass upper bound in the height-counting
normalization. -/
theorem characteristicTwoWeierstrass_pointCount {k : Type} [Field k] [Fintype k]
    (W : WeierstrassCurve k) (char : ringChar k=2) (large : 64 ≤ Fintype.card k) :
    ({p : Vec k 2 | W.toAffine.Equation (p 0) (p 1)}.ncard : ℝ) ≤
      residueSize k + 22*Real.sqrt (residueSize k) := by
  let Z := {p : Vec k 2 | W.toAffine.Equation (p 0) (p 1)}
  let e : Z ≃ WeierstrassPole.RationalPoint W.toAffine :=
    ⟨fun p ↦ ⟨(p.val 0,p.val 1),p.property⟩,fun p ↦ ⟨![p.val.1,p.val.2],p.property⟩,
      fun p ↦ Subtype.ext (by ext i; fin_cases i <;> rfl),fun _ ↦ rfl⟩
  have bound := WeierstrassPole.characteristicTwo_rationalPoint_card W.toAffine char large
  rw [←Nat.card_congr e,Nat.card_coe_set_eq] at bound
  have est : (Z.ncard : ℝ) ≤ (Fintype.card k : ℝ) + 22*((Fintype.card k).sqrt : ℝ) := by
    exact_mod_cast bound
  exact est.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left Real.nat_sqrt_le_real_sqrt
    (by norm_num : (0:ℝ) ≤ 22)))

/-- Every geometrically integral affine plane cubic satisfies the required
uniform one-sided estimate in every characteristic. -/
theorem finiteField_planeCubic_proved : finiteFieldSmoothProjectivePlaneCubicCount := by
  apply finiteField_planeCubic_of_weierstrassUpper 1210 100 (by norm_num)
  intro k _ _ large W
  have enough : 100 ≤ Fintype.card k := by exact_mod_cast large
  by_cases char : ringChar k = 2
  · exact (characteristicTwoWeierstrass_pointCount W char (by omega)).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (by norm_num : (22:ℝ) ≤ 1210) (Real.sqrt_nonneg _)))
  · exact oddWeierstrass_pointCount W char (by rwa [Nat.card_eq_fintype_card])

/-- The cubic point estimate in all dimensions and all characteristics. -/
theorem finiteFieldCubic_count (n : ℕ) : finiteFieldHypersurfaceCountAt n 3 :=
  finiteFieldCubicCount_of_smoothPlane finiteField_planeCubic_proved n

/-- After enlarging the error constant to include the bounded range of
field sizes, the cubic bound holds over every finite field without a
threshold. The constant is chosen before the field and the equation. -/
theorem finiteFieldCubic_count_allSizes (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : Type) [Field k] [Fintype k] (F : Poly k (n+1)),
      F.totalDegree = 3 → Irreducible (geometric F) → let q : ℝ := Fintype.card k
      CardBound {x : Vec k (n+1) | MvPolynomial.eval x F = 0} (q^n + C*q^((n:ℝ)-1/2)) := by
  obtain ⟨c,Q,cp,_,count⟩ := finiteFieldCubic_count n
  let C := max c (Q^(3/2:ℝ))
  refine ⟨C,cp.trans (le_max_left ..),?_⟩
  intro k _ _ F degree irr q
  have qp : 0 < q := by dsimp only [q]; exact_mod_cast (Fintype.card_pos (α:=k))
  have errorPos := Real.rpow_nonneg qp.le ((n:ℝ)-1/2)
  by_cases large : Q ≤ q
  · exact (count k large F degree irr).weaken (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (le_max_left ..) errorPos))
  · let Z := {x : Vec k (n+1) | MvPolynomial.eval x F=0}
    have raw := Set.ncard_le_ncard (Set.subset_univ Z)
    rw [Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin] at raw
    have all : (Z.ncard : ℝ) ≤ q^(n+1) := by dsimp only [q]; exact_mod_cast raw
    have power : q^(n+1) = q^(3/2:ℝ)*q^((n:ℝ)-1/2) := by
      rw [←Real.rpow_add qp,show (3/2:ℝ)+((n:ℝ)-1/2)=((n+1:ℕ):ℝ) by push_cast; ring,
        Real.rpow_natCast]
    have coeff : q^(3/2:ℝ) ≤ C := (Real.rpow_le_rpow qp.le (le_of_not_ge large)
      (by norm_num : (0:ℝ)≤3/2)).trans (le_max_right ..)
    exact ⟨Set.toFinite _,all.trans (power.le.trans ((mul_le_mul_of_nonneg_right coeff errorPos).trans
      (le_add_of_nonneg_left (pow_nonneg qp.le n))))⟩

/-- Only plane curves of degree at least four remain in the all-degree
finite-field input to the global determinant bound. -/
theorem finiteFieldHypersurfaceCount_of_higherPlane
    (curves : ∀ δ : ℕ,4≤δ → finiteFieldCountWithoutCentre 1 δ) : Claim.finiteFieldHypersurfaceCount :=
  finiteFieldHypersurfaceCount_of_planeCubicAndBertini finiteField_planeCubic_proved curves
    (fun n δ d h ↦ finiteFieldGenericHyperplane_proved n δ d (by omega))

end DimensionGrowth
