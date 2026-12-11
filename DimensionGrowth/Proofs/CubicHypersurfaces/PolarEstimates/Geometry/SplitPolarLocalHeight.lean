/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.BinaryOutputLift
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.FullBinaryOutputChart

/-! A split polar on the intermediate plane in the quadric-span count in effective rank eight. Cofactor
vectors recover the Plücker coordinates of both factor hyperplanes.
The two factors may be defined over an extension of the ground field. -/

public noncomputable section
open Matrix Module
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

private theorem cofactorLinear_bound {r : ℕ} (v : AbsoluteValue k ℝ) {c : ℝ} (hc : 1 ≤ c)
    (cost : IsNonarchimedean v ∨ (r+1:ℕ) ≤ c) (p : (Fin r → Fin n) → k)
    (i : Fin (r+1) → Fin n) (f : Vec k n →ₗ[k] k) {P Z : ℝ}
    (bound : ∀ j, v (p j) ≤ P) (axes : ∀ t, v (f (Pi.single t 1)) ≤ Z) :
    v (f (binaryOutputLift p i)) ≤ c*(P*Z) := by
  rw [binaryOutputLift,map_sum]
  apply binaryChart_sumBound v hc (by simpa using cost)
  intro j
  simpa [smul_eq_mul,map_mul,map_pow] using mul_le_mul (bound (i ∘ j.succAbove)) (axes (i j))
    (v.nonneg _) ((v.nonneg _).trans (bound (i ∘ j.succAbove)))

/-- Recover an individual ordered product from the polarized quadratic
and the two diagonal evaluations. This costs one at finite places. -/
private theorem orderedFactor_bound (v : AbsoluteValue k ℝ) {c Z : ℝ} (hc : 1 ≤ c)
    (cost : IsNonarchimedean v ∨ 2 ≤ c) (hz : 0 ≤ Z) (x y : k)
    (sum : v (x+y) ≤ c*Z) (prod : v (x*y) ≤ Z^2) : v x ≤ c^2*Z := by
  by_cases small : v x ≤ Z
  · exact small.trans (le_mul_of_one_le_left hz (one_le_pow₀ hc))
  have large := le_of_not_ge small
  have xp := hz.trans_lt (lt_of_not_ge small)
  have h₁ : v ((x+y)*x) ≤ c*Z*v x := by rw [map_mul]; exact mul_le_mul_of_nonneg_right sum (v.nonneg _)
  have h₂ : v (x*y) ≤ c*Z*v x := prod.trans (by
    calc Z^2=Z*Z := sq _
         _ ≤ Z*v x := mul_le_mul_of_nonneg_left large hz
         _ ≤ c*Z*v x := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hz hc) (v.nonneg _))
  have bound := binaryChart_subBound v hc cost _ _ h₁ h₂
  rw [show (x+y)*x-x*y=x^2 by ring,map_pow] at bound
  exact le_of_mul_le_mul_right ((sq (v x)).symm.le.trans (bound.trans_eq (by ring))) xp

theorem splitPolar_localHeight [CharZero k] [Nonempty (Fin n)] {F : Poly k n}
    (hom : F.IsHomogeneous 3) (W : Matrix (Fin 1) (Fin n) k) (w z l : Vec k n)
    (pair : ∀ d, W *ᵥ d=0 → ∀ x y, prependFlagRow w W *ᵥ x=0 → prependFlagRow w W *ᵥ y=0 →
      x ⬝ᵥ hessian F d *ᵥ y=(w ⬝ᵥ d)*((z ⬝ᵥ x)*(l ⬝ᵥ y)+(z ⬝ᵥ y)*(l ⬝ᵥ x)))
    (v : AbsoluteValue k ℝ) {c : ℝ} (hc : 1 ≤ c) (cost : IsNonarchimedean v ∨ 3 ≤ c)
    (t : Fin 2 → Fin n) (i j : Fin 3 → Fin n) :
    let D := prependFlagRow w W
    let A := ⨆ i, v (rowMinor W i)
    let P := ⨆ i, v (rowMinor D i)
    let M := ⨆ b : Fin n × Fin n × Fin n, v (hessian F (Pi.single b.1 1) b.2.1 b.2.2)
    v ((2:k)*rowMinor D t*rowMinor (prependFlagRow z D) i*rowMinor (prependFlagRow l D) j) ≤ c^5*A*P^2*M := by
  classical
  intro D A P M
  let d := binaryOutputLift (rowMinor W) t
  let X := binaryOutputLift (rowMinor D)
  have wc (b) : v (rowMinor W b) ≤ A := Finite.le_ciSup (fun j ↦ v (rowMinor W j)) b
  have pc (b) : v (rowMinor D b) ≤ P := Finite.le_ciSup (fun j ↦ v (rowMinor D j)) b
  have raw (a b c) : v (hessian F (Pi.single a 1) b c) ≤ M :=
    Finite.le_ciSup (fun s : Fin n × Fin n × Fin n ↦ v (hessian F (Pi.single s.1 1) s.2.1 s.2.2)) (a,b,c)
  have cost2 := cost.imp_right (show (3:ℝ) ≤ c → 2 ≤ c by intro h; linarith)
  have dw := binaryOutputLift_in_kernel W t
  have dx (a) := binaryOutputLift_in_kernel D a
  have entry (a b : Fin n) : v (hessian F d a b) ≤ c*(A*M) := by
    let f := (LinearMap.proj (R:=k) b).comp ((LinearMap.proj (R:=k) a).comp (cubicHessianMap F))
    have value (x : Vec k n) : f x=hessian F x a b := congrFun (congrFun (cubicHessianMap_apply hom x) a) b
    rw [←value]
    exact cofactorLinear_bound v hc (by simpa using cost2) _ _ _ wc (fun a' ↦ (value _ ▸ raw a' a b))
  have mx (a : Fin n) (b) : v ((hessian F d *ᵥ X b) a) ≤ c*(P*(c*(A*M))) := by
    apply cofactorLinear_bound v hc (by simpa using cost) _ _ (dotProductEquiv k _ ((hessian F d).row a)) pc
    intro i
    change v ((hessian F d).row a ⬝ᵥ Pi.single i 1) ≤ _
    rw [dotProduct_single_one]
    exact entry a i
  let Z := c*(P*(c*(P*(c*(A*M)))))
  have bounded (a b) : v (X a ⬝ᵥ hessian F d *ᵥ X b) ≤ Z := by
    rw [dotProduct_comm]
    apply cofactorLinear_bound v hc (by simpa using cost) _ _ (dotProductEquiv k _ (hessian F d *ᵥ X b)) pc
    intro j
    change v ((hessian F d *ᵥ X b) ⬝ᵥ Pi.single j 1) ≤ _
    rw [dotProduct_single_one]
    exact mx j b
  have ht (a b) := pair d dw (X a) (X b) (dx a) (dx b)
  let f (a b) := (2:k)*(w ⬝ᵥ d)*(z ⬝ᵥ X a)*(l ⬝ᵥ X b)
  have sym (a b) : f a b+f b a=2*(X a ⬝ᵥ hessian F d *ᵥ X b) := by rw [ht]; dsimp [f]; ring
  have diag (a) : f a a=X a ⬝ᵥ hessian F d *ᵥ X a := by rw [ht]; dsimp [f]; ring
  have two : v (2:k) ≤ c := by
    have b := binaryChart_sumBound (ι:=Fin 2) v hc (by simpa using cost2) (fun _ ↦ (1:k)) (T:=1) (by simp)
    simpa using b
  have hz : 0 ≤ Z := (v.nonneg _).trans (bounded i i)
  have bound := orderedFactor_bound v hc cost2 hz (f i j) (f j i)
    (by rw [sym,map_mul]; exact mul_le_mul two (bounded i j) (v.nonneg _) (zero_le_one.trans hc))
    (by rw [show f i j*f j i=f i i*f j j by dsimp [f]; ring,diag,diag,map_mul,sq]
        exact mul_le_mul (bounded i i) (bounded j j) (v.nonneg _) hz)
  have ident : f i j=2*rowMinor D t*rowMinor (prependFlagRow z D) i*rowMinor (prependFlagRow l D) j := by
    dsimp only [f,d,X,D]
    rw [binaryOutputLift_dot,binaryOutputLift_dot,binaryOutputLift_dot]
  rw [←ident]
  exact bound.trans_eq (by dsimp only [Z]; ring)

end DimensionGrowth
