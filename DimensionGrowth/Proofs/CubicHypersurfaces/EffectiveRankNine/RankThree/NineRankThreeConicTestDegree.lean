/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicTestPolynomials
import TauCeti.Algebra.MvPolynomial.Degrees

/-! The incidence has ten tests of degree at most eight, uniformly in
the flag, the field and the coefficients of its cubic. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.QuadricConicFlatData
variable {k K : Type} [Field k] [Field K]

theorem tests_degree {n : ℕ} (D : QuadricConicFlatData k) (ι : k →+* K)
    (grad : ∀ i,(D.gradient i).totalDegree≤2) (outputs : ∀ i,(D.outputs i).totalDegree≤2) (linear : D.linear.totalDegree≤2)
    (s : Vec (Poly K n) 2) (h : Vec (Poly K n) 9) (a : Poly K n) (w : Vec (Poly K n) (6+3))
    (ds : ∀ i,(s i).totalDegree≤1) (dh : ∀ i,(h i).totalDegree≤1) (da : a.totalDegree≤1) (dw : ∀ i,(w i).totalDegree≤1)
    (i : Fin (6+4)) : (D.tests ((C : K →+* Poly K n).comp ι) s h a w i).totalDegree≤8 := by
  let η := (C : K →+* Poly K n).comp ι
  have cn (a : k) : (η a).totalDegree=0 := by simp [η]
  let dotD {m p d : ℕ} (x y : Vec (Poly K n) m) (dx : ∀ i,(x i).totalDegree≤p) (dy : ∀ i,(y i).totalDegree≤d) :
      (x ⬝ᵥ y).totalDegree≤p+d := totalDegree_finsetSum_le fun i _ ↦ (totalDegree_mul ..).trans (Nat.add_le_add (dx i) (dy i))
  let matrixD {m l d : ℕ} (A : Matrix (Fin m) (Fin l) k) (x : Vec (Poly K n) l) (dx : ∀ i,(x i).totalDegree≤d) (i : Fin m) :
      ((A.map η *ᵥ x) i).totalDegree≤d := by
    exact (dotD (A.map η i) x (fun j ↦ (cn (A i j)).le) dx).trans_eq (Nat.zero_add _)
  let poly {m r d : ℕ} (P : Poly k m) (x : Vec (Poly K n) m) (dp : P.totalDegree≤r) (dx : ∀ i,(x i).totalDegree≤d) :
      (eval₂ η x P).totalDegree≤r*d := (totalDegree_eval₂_C_comp_le P ι (fun i _ ↦ dx i)).trans (Nat.mul_le_mul_right _ dp)
  let σ := s 0+s 1
  let U := s 0*s 1
  let t := a • ((D.slope.map η)*ᵥh)
  let f := σ • w+U • (fun i ↦ eval₂ η h (D.gradient i))
  let T := front (n:=3) f+σ^2 • (fun i ↦ eval₂ η t (D.outputs i))
  let W := D.mixedLift.map η*ᵥt
  let Z := η ∘ D.axisLift
  have sd : σ.totalDegree≤1 := (totalDegree_add ..).trans (max_le (ds _) (ds _))
  have sqd : (σ^2).totalDegree≤2 := (totalDegree_pow ..).trans (by omega)
  have ud : U.totalDegree≤2 := (totalDegree_mul ..).trans (Nat.add_le_add (ds _) (ds _))
  have td (i : Fin 3) : (t i).totalDegree≤2 := (totalDegree_mul ..).trans (Nat.add_le_add da (matrixD D.slope h dh i))
  have fd (i : Fin 9) : (f i).totalDegree≤4 := (totalDegree_add ..).trans (max_le
    (((totalDegree_mul ..).trans (Nat.add_le_add sd (dw i))).trans (by decide))
    ((totalDegree_mul ..).trans (Nat.add_le_add ud (poly _ _ (grad i) dh))))
  have Td (i : Fin 6) : (T i).totalDegree≤6 := (totalDegree_add ..).trans (max_le ((fd _).trans (by decide))
    ((totalDegree_mul ..).trans (Nat.add_le_add sqd (poly _ _ (outputs i) td))))
  have wd (i : Fin 6) : (W i).totalDegree≤2 := matrixD D.mixedLift t td _
  have sm (j : ℕ) (P : Poly K n) : ((j:Poly K n)*P).totalDegree≤P.totalDegree := (totalDegree_mul ..).trans (by rw [← map_natCast (C : K →+* Poly K n) j, totalDegree_C, zero_add])
  have eq₂ : (σ^2*(4*t 0*((η ∘ D.quadratic) ⬝ᵥ t)-W ⬝ᵥ ((D.tangent.map η)*ᵥW))-2*(Z ⬝ᵥ T)).totalDegree≤6 :=
    (totalDegree_sub ..).trans (max_le ((totalDegree_mul ..).trans (Nat.add_le_add sqd ((totalDegree_sub ..).trans (max_le
      ((totalDegree_mul ..).trans (Nat.add_le_add ((sm 4 _).trans (td _)) (dotD _ _ (fun i ↦ (cn _).le) td)))
      (dotD _ _ wd (matrixD D.tangent W wd))))))
      ((sm 2 _).trans (dotD _ _ (fun i ↦ (cn _).le) Td)))
  have eq₁ : (4*t 0*(σ^2*eval₂ η t D.linear+(back (m:=6) f) ⬝ᵥ (η ∘ D.axis))-2*(W ⬝ᵥ T)).totalDegree≤8 :=
    (totalDegree_sub ..).trans (max_le ((totalDegree_mul ..).trans (Nat.add_le_add ((sm 4 _).trans (td _))
      ((totalDegree_add ..).trans (max_le ((totalDegree_mul ..).trans (Nat.add_le_add sqd (poly _ _ linear td)))
        ((dotD _ _ (fun i ↦ fd _) (fun i ↦ (cn _).le)).trans (by decide)))))) ((sm 2 _).trans (dotD _ _ wd Td)))
  cases i using Fin.addCases with
  | left i =>
    rw [tests,Fin.append_left]
    exact ((totalDegree_sub ..).trans (max_le (matrixD D.projection T Td _) (Td _))).trans (by decide)
  | right i =>
    rw [tests,Fin.append_right]
    fin_cases i
    · exact eq₂.trans (by decide)
    · exact eq₁
    · exact sd.trans (by decide)
    · exact (td _).trans (by decide)

end DimensionGrowth.QuadricConicFlatData
