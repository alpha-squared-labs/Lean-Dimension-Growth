/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryTwistValues
import TauCeti.Algebra.MvPolynomial.Degrees

/-! Uniform degree bounds for the polynomials defining the original
singular twist family, including the three vanishing conditions. -/

public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.SixPolarBinaryModel
variable {k : Type} [Field k] (M : SixPolarBinaryModel k)

theorem twistPolynomials_degrees :
    M.twistPolynomials.coefficient.totalDegree≤2 ∧ (∀ i,(M.twistPolynomials.frequency i).totalDegree≤3) ∧
      M.twistPolynomials.phase.totalDegree≤4 ∧ (∀ i,(M.twistPolynomials.outputs i).totalDegree≤3) := by
  let s := front (m:=12) (n:=5) (X : Vec (Poly k 17) 17)
  let z := back (m:=12) (n:=5) (X : Vec (Poly k 17) 17)
  let x : Vec (Poly k 17) 3 := front (m:=3) (n:=2) z
  let p : Vec (Poly k 17) 3 := front (m:=3) (n:=5) (front (m:=8) (n:=4) s)
  let h : Vec (Poly k 17) 2 := front (m:=2) (n:=2) (back (m:=8) (n:=4) s)
  let w : Vec (Poly k 17) 2 := back (m:=2) (n:=2) (back (m:=8) (n:=4) s)
  let a : Vec (Poly k 17) 2 := back (m:=3) (n:=2) z
  have dx (i) : (x i).totalDegree≤1 := (totalDegree_X ..).le
  have dp (i) : (p i).totalDegree≤1 := (totalDegree_X ..).le
  have dh (i) : (h i).totalDegree≤1 := (totalDegree_X ..).le
  have dw (i) : (w i).totalDegree≤1 := (totalDegree_X ..).le
  have da (i) : (a i).totalDegree≤1 := (totalDegree_X ..).le
  have plus (i) : ((x+p) i).totalDegree≤1 := (totalDegree_add ..).trans (max_le (dx i) (dp i))
  have lin {n : ℕ} (u : Vec k n) (v : Vec (Poly k 17) n) (dv : ∀ i,(v i).totalDegree≤1) :
      (∑ i,C (u i)*v i).totalDegree≤1 := totalDegree_finsetSum_le fun i _ ↦
    (totalDegree_mul ..).trans (by rw [totalDegree_C,zero_add];exact dv i)
  have ev (v : Vec (Poly k 17) 3) (dv : ∀ i,(v i).totalDegree≤1) (Q : Poly k 3) :
      (eval₂Hom C v Q).totalDegree≤Q.totalDegree := by
    change (aeval v Q).totalDegree≤_
    exact (totalDegree_aeval_le (D:=1) Q (fun i _ ↦ dv i)).trans (by rw [mul_one])
  let f (v : Vec (Poly k 17) 3) := ∑ i,C (M.factor (Pi.single i 1))*v i
  let D (v : Vec (Poly k 17) 3) (i : Fin 2) := eval₂Hom C v (M.mixed i)
  let A (i : Fin 2) := ∑ j,C (M.matrix i j)*h j
  have df v dv : (f v).totalDegree≤1 := lin _ _ dv
  have dD v dv i : (D v i).totalDegree≤2 := (ev v dv _).trans (M.homogeneous i).totalDegree_le
  have dA i : (A i).totalDegree≤1 := lin _ _ dh
  have scal (b : Poly k 17) (B : ℕ) (low : b.totalDegree≤B) (c : Poly k 17) (D : ℕ) (hi : c.totalDegree≤D) :
      (b*c).totalDegree≤B+D := (totalDegree_mul ..).trans (Nat.add_le_add low hi)
  have add {b c : Poly k 17} {d : ℕ} (l : b.totalDegree≤d) (r : c.totalDegree≤d) :
      (b+c).totalDegree≤d := (totalDegree_add ..).trans (max_le l r)
  have mul {b c : Poly k 17} {d e : ℕ} (l : b.totalDegree≤d) (r : c.totalDegree≤e) :
      (b*c).totalDegree≤d+e := scal _ _ l _ _ r
  have tr : (2:Poly k 17).totalDegree≤0 := by simpa only [map_ofNat] using (totalDegree_C (σ:=Fin 17) (2:k)).le
  have dG v dv : (eval₂Hom C v M.ternary.residual).totalDegree≤3 := (ev v dv _).trans M.ternary.cubic.totalDegree_le
  refine ⟨add (mul (da 0) (df x dx)) (mul (da 1) (df (x+p) plus)),fun i ↦ ?_,?_,fun i ↦ ?_⟩
  · exact add (add (mul (da 0) (dD x dx i)) (mul (da 1) (add (dD (x+p) plus i) (mul (mul tr (df (x+p) plus)) (dA i)))))
      ((dw i).trans (by decide))
  · have q : (∑ i,h i*A i).totalDegree≤2 := totalDegree_finsetSum_le (fun i _ ↦ mul (dh i) (dA i))
    have mix : (∑ i,D (x+p) i*h i).totalDegree≤3 := totalDegree_finsetSum_le (fun i _ ↦ mul (dD _ plus i) (dh i))
    exact add (mul (da 0) (dG x dx)) (mul (da 1) (add (add (mul (df (x+p) plus) q) mix) (dG (x+p) plus)))
  · cases i using Fin.addCases (m:=5) (n:=3) with
    | left i =>
      change (Fin.append (fun i ↦ a 1*eval₂Hom C (x+p) (M.ternary.outputs i)) x (i.castAdd 3)).totalDegree≤3
      rw [Fin.append_left]
      exact mul (da 1) ((ev _ plus _).trans (M.ternary.quadratic i).totalDegree_le)
    | right i =>
      change (Fin.append (fun i ↦ a 1*eval₂Hom C (x+p) (M.ternary.outputs i)) x (i.natAdd 5)).totalDegree≤3
      rw [Fin.append_right]
      exact (dx i).trans (by decide)

end DimensionGrowth.SixPolarBinaryModel
