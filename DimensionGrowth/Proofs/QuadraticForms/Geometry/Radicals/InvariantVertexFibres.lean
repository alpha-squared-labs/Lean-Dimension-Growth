/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.InvariantBinaryPolars
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.InvariantPlaneDifferences

/-! When the critical quadric vanishes identically, either the whole
binary block vanishes or its radical is a vertex direction globally.
In the latter case each fibre is contained in two vertex translates. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

theorem invariantBinary_zeroLevel_cases {k : Type} [Field k] [CharZero k] {n : ℕ}
    (D : Submodule k (Vec k n)) (b : Basis (Fin 2) k D) (L : D →ₗ[k] Vec k n)
    (sym : ∀ u v : D, L u ⬝ᵥ (v:Vec k n) = L v ⬝ᵥ (u:Vec k n))
    (zero : invariantBinaryLevelQuadric L (b 0) (b 1) = 0) :
    (∀ u : D, ∀ w ∈ D, L u ⬝ᵥ w = 0) ∨ ∃ u : D, L u ⬝ᵥ (u:Vec k n) ≠ 0 ∧
      ∀ (w : D) (x : Vec k n), (L u ⬝ᵥ (u:Vec k n))*(L w ⬝ᵥ x) = (L u ⬝ᵥ (w:Vec k n))*(L u ⬝ᵥ x) := by
  let u := b 0
  let v := b 1
  let A := L u ⬝ᵥ (u:Vec k n)
  let m := L u ⬝ᵥ (v:Vec k n)
  let C := L v ⬝ᵥ (v:Vec k n)
  have rep (w : D) : w = b.equivFun w 0 • u+b.equivFun w 1 • v := by
    simpa only [Fin.sum_univ_two] using (b.sum_equivFun w).symm
  have det : A*C-m^2 = 0 := by
    by_contra ne
    exact (invariantBinaryLevelQuadric_regular L u v (sym v u) ne).1 zero
  have val (x : Vec k n) : A*(L v ⬝ᵥ x)^2-2*m*(L u ⬝ᵥ x)*(L v ⬝ᵥ x)+C*(L u ⬝ᵥ x)^2 = 0 := by
    have form (z : Vec k n) : eval x (linForm z) = z ⬝ᵥ x := by simp [linForm,dotProduct]
    simpa [invariantBinaryLevelQuadric,A,m,C,u,v,form] using congrArg (eval x) zero
  by_cases ha : A ≠ 0
  · right
    refine ⟨u,ha,?_⟩
    intro w x
    have z : (A*(L v ⬝ᵥ x)-m*(L u ⬝ᵥ x))^2 = 0 := by linear_combination A*val x-(L u ⬝ᵥ x)^2*det
    have cross := sub_eq_zero.mp (sq_eq_zero_iff.mp z)
    rw [rep w]
    simp only [map_add,map_smul,Submodule.coe_add,Submodule.coe_smul_of_tower,add_dotProduct,smul_dotProduct,
      dotProduct_add,dotProduct_smul,smul_eq_mul]
    change A*(b.equivFun w 0*(L u ⬝ᵥ x)+b.equivFun w 1*(L v ⬝ᵥ x)) =
      (b.equivFun w 0*A+b.equivFun w 1*m)*(L u ⬝ᵥ x)
    linear_combination b.equivFun w 1*cross
  by_cases hc : C ≠ 0
  · right
    refine ⟨v,hc,?_⟩
    intro w x
    have z : (C*(L u ⬝ᵥ x)-m*(L v ⬝ᵥ x))^2 = 0 := by linear_combination C*val x-(L v ⬝ᵥ x)^2*det
    have cross := sub_eq_zero.mp (sq_eq_zero_iff.mp z)
    rw [rep w]
    simp only [map_add,map_smul,Submodule.coe_add,Submodule.coe_smul_of_tower,add_dotProduct,smul_dotProduct,
      dotProduct_add,dotProduct_smul,smul_eq_mul,sym v u]
    change C*(b.equivFun w 0*(L u ⬝ᵥ x)+b.equivFun w 1*(L v ⬝ᵥ x)) =
      (b.equivFun w 0*m+b.equivFun w 1*C)*(L v ⬝ᵥ x)
    linear_combination b.equivFun w 0*cross
  push Not at ha hc
  have mm : m = 0 := sq_eq_zero_iff.mp (by simpa [ha,hc] using det)
  left
  intro w y hy
  let z : D := ⟨y,hy⟩
  have exp : y = b.equivFun z 0 • (u:Vec k n)+b.equivFun z 1 • (v:Vec k n) := congrArg Subtype.val (rep z)
  rw [rep w,exp]
  simp only [map_add,map_smul,add_dotProduct,smul_dotProduct,dotProduct_add,dotProduct_smul,smul_eq_mul,sym v u]
  change _*( _*A + _*m) + _*(_*m+_*C) = 0
  simp [ha,hc,mm]

/-- The rank-one singular fibre at an actual origin is contained in at
most two parallel vertex translates. The residue-class cost allows
differences up to twice the original archimedean width. -/
theorem invariantBinary_vertexFibreCount {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Poly K n) (D : Submodule K (Vec K n)) (a : Vec K n) (L : D →ₗ[K] Vec K n)
    (u : D) (x : Vec K n) (B : ℝ) (pos : 0 ≤ B) (free : shortFree F B) (orig : x ∈ zeroBox F B)
    (off : a ⬝ᵥ x ≠ 0) (sub : ∀ w : D, a ⬝ᵥ (w:Vec K n) = 0)
    (factor : ∀ w : D, polar F w = linForm a*linForm (L w)) (nu : L u ⬝ᵥ (u:Vec K n) ≠ 0)
    (rank : ∀ (w : D) (z : Vec K n), (L u ⬝ᵥ (u:Vec K n))*(L w ⬝ᵥ z) = (L u ⬝ᵥ (w:Vec K n))*(L u ⬝ᵥ z)) :
    CardBound {z ∈ zeroBox F B | D.mkQ z = D.mkQ x} (2*(2:ℝ)^(n*finrank ℚ K)) := by
  classical
  let ℓ (z : Vec K n) := L u ⬝ᵥ z
  let level (z : Vec K n) := ℓ (z-x)
  let S := {z ∈ zeroBox F B | D.mkQ z = D.mkQ x}
  let g : Polynomial K := Polynomial.X*(Polynomial.X+Polynomial.C (2*ℓ x))
  have monic : g.Monic := Polynomial.monic_X.mul (Polynomial.monic_X_add_C _)
  have deg : g.natDegree ≤ 2 := (Polynomial.natDegree_mul_le ..).trans (show
    (Polynomial.X : Polynomial K).natDegree + (Polynomial.X+Polynomial.C (2*ℓ x)).natDegree ≤ 2 from by
      rw [Polynomial.natDegree_X,Polynomial.natDegree_X_add_C])
  apply vertexRadical_quadraticFibre_count pos free S (fun z hz ↦ hz.1.1) level g monic.ne_zero deg
  · intro z hz
    have inside : z-x ∈ D := (Submodule.Quotient.mk_eq_zero D).mp ((D.mkQ.map_sub z x).trans (sub_eq_zero.mpr hz.2))
    let w : D := ⟨z-x,inside⟩
    have eq := invariantPolar_lineDifference F w a (L w) x (factor w) (sub w)
    change 2*(eval (x+(z-x)) F-eval x F) = _ at eq
    rw [add_sub_cancel,hz.1.2,orig.2,sub_zero,mul_zero] at eq
    have roots := (mul_eq_zero.mp eq.symm).resolve_left off
    simp only [g,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
    change (L u ⬝ᵥ (w:Vec K n))*((L u ⬝ᵥ (w:Vec K n))+2*(L u ⬝ᵥ x)) = 0
    linear_combination (L u ⬝ᵥ (u:Vec K n))*roots - 2*rank w x - rank w w
  · intro z hz y hy same
    have inside : z-y ∈ D := (Submodule.Quotient.mk_eq_zero D).mp ((D.mkQ.map_sub z y).trans
      (sub_eq_zero.mpr (hz.2.trans hy.2.symm)))
    let w : D := ⟨z-y,inside⟩
    have ly : L u ⬝ᵥ (w:Vec K n) = 0 := by
      change L u ⬝ᵥ (z-x) = L u ⬝ᵥ (y-x) at same
      simp only [dotProduct_sub,sub_left_inj] at same
      change L u ⬝ᵥ (z-y) = 0
      rw [dotProduct_sub,same,sub_self]
    have lw : L w = 0 := by
      funext i
      have hit := rank w (Pi.single i (1:K))
      simp [ly] at hit
      exact hit.resolve_left nu
    change polar F (w:Vec K n) = 0
    simp [factor w,lw,linForm]

end DimensionGrowth
