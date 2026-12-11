/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.SegreSplitPairCoordinates
import DimensionGrowth.Proofs.Algebra.FiniteFields.FiniteFieldQuadricCount

/-! On the three pieces of a proportional split Segre fibre the phase
is affine linear in three coordinates. The scalar exclusions on the
piece with both factors aligned include one quadric. -/

@[expose] public noncomputable section
open MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k]

def segreAlignedMask (a : k) (z : Vec k 3) : Prop :=
  z 0≠0 ∧ z 0+1≠0 ∧ z 1≠0 ∧ z 1+1≠0 ∧ z 2≠0 ∧ a-z 2≠0 ∧
    a*(z 0+1)*(z 1+1)-z 2*(z 0+z 1+1)≠0

def segreSideMask (z : Vec k 3) : Prop := z 0≠0 ∧ z 0+1≠0 ∧ z 2≠0

private def alignedEquation (a : k) : Poly k 3 :=
  C a*(X 0+1)*(X 1+1)-X 2*(X 0+X 1+1)

private theorem alignedEquation_ne (a : k) : alignedEquation a≠0 := by
  intro zero
  have ev := congrArg (eval (![-1,1,1] : Vec k 3)) zero
  simp [alignedEquation] at ev

private theorem alignedEquation_degree (a : k) : (alignedEquation a).totalDegree≤2 := by
  have lin (i : Fin 3) : (X i+1 : Poly k 3).totalDegree≤1 := (totalDegree_add ..).trans (by simp)
  have tri : (X 0+X 1+1 : Poly k 3).totalDegree≤1 := (totalDegree_add ..).trans
    (max_le ((totalDegree_add ..).trans (by simp)) (by simp))
  have scaled : (C a*(X 0+1) : Poly k 3).totalDegree≤1 := (totalDegree_mul ..).trans (by simpa using lin 0)
  exact (totalDegree_sub ..).trans (max_le ((totalDegree_mul ..).trans (Nat.add_le_add scaled (lin 1)))
    ((totalDegree_mul ..).trans (Nat.add_le_add (by simp) tri)))

private def alignedMaskPoly (a : k) : Poly k 3 :=
  X 0*(X 0+1)*X 1*(X 1+1)*X 2*(C a-X 2)*alignedEquation a

private theorem alignedMaskPoly_ne (a : k) : alignedMaskPoly a≠0 := by
  have xp (i : Fin 3) : (X i+1 : Poly k 3)≠0 := fun eq ↦ (one_ne_zero : (1:k)≠0) (by simpa using congrArg (eval (0 : Vec k 3)) eq)
  have nc : (C a-X 2 : Poly k 3)≠0 := by
    intro h
    have ev := congrArg (eval (![0,0,a+1] : Vec k 3)) h
    simp at ev
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (X_ne_zero _) (xp _))
    (X_ne_zero _)) (xp _)) (X_ne_zero _)) nc) (alignedEquation_ne _)

private theorem alignedMaskPoly_degree (a : k) : (alignedMaskPoly a).totalDegree≤8 := by
  have prod {f g : Poly k 3} {m n : ℕ} (u : f.totalDegree≤m) (v : g.totalDegree≤n) :
      (f*g).totalDegree≤m+n := (totalDegree_mul ..).trans (Nat.add_le_add u v)
  have var (i : Fin 3) : (X i : Poly k 3).totalDegree≤1 := by simp
  have lin (i : Fin 3) : (X i+1 : Poly k 3).totalDegree≤1 := (totalDegree_add ..).trans (by simp)
  have sub : (C a-X 2 : Poly k 3).totalDegree≤1 := (totalDegree_sub ..).trans (by simp)
  exact prod (prod (prod (prod (prod (prod (var 0) (lin 0)) (var 1)) (lin 1)) (var 2)) sub) (alignedEquation_degree a)

private theorem segreMaskedLinearSum [Fintype k] (ψ : AddChar k ℂ) (nt : ψ≠1)
    (H : Poly k 3) (nh : H≠0) (m : ℕ) (deg : H.totalDegree≤m) (A : Vec k 3) (nz : A≠0) (c : k) :
    ‖∑ z : Vec k 3,if eval z H≠0 then ψ (c+dot A z) else 0‖ ≤ m*(residueSize k)^2 := by
  let f (z : Vec k 3) := ψ (c+dot A z)
  let Z := Finset.univ.filter (fun z : Vec k 3 ↦ eval z H=0)
  have allz : ∑ z,f z=0 := by simp only [f,AddChar.map_add_eq_mul,←Finset.mul_sum,sum_char_dot ψ nt,ite_eq_right nz,mul_zero]
  have split : (∑ z,if eval z H≠0 then f z else 0)+(∑ z∈Z,f z)=0 := by
    apply Eq.trans _ allz
    rw [Finset.sum_filter,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ ↦ by by_cases h : eval z H=0 <;> simp [h]
  have pts : (Z : Set _)={z : Vec k 3 | eval z H=0} := by ext;simp [Z]
  have count := finiteFieldPolynomial_zeroCard (n:=2) H nh
  rw [←pts,Set.ncard_coe_finset] at count
  rw [show (∑ z,if eval z H≠0 then ψ (c+dot A z) else 0)= -(∑ z∈Z,f z) from eq_neg_of_add_eq_zero_left split,norm_neg]
  refine (norm_sum_le ..).trans ?_
  simp only [f,AddChar.norm_apply,Finset.sum_const,nsmul_eq_mul,mul_one,residueSize]
  exact_mod_cast count.trans (Nat.mul_le_mul_right _ deg)

/-- The central piece costs at most eight field squares for every
nonconstant twist, including zero output and coincident exclusions. -/
theorem segreSplitAligned_centralSum [Fintype k] (ψ : AddChar k ℂ) (nt : ψ≠1) (a : k) (A : Vec k 3) (nz : A≠0) :
    ‖∑ z : Vec k 3,if segreAlignedMask a z then ψ (dot A z) else 0‖≤8*(residueSize k)^2 := by
  have eq (z : Vec k 3) : eval z (alignedMaskPoly a)≠0 ↔ segreAlignedMask a z := by
    simp [alignedMaskPoly,alignedEquation,segreAlignedMask,and_assoc]
  simpa only [eq,zero_add,Nat.cast_ofNat] using segreMaskedLinearSum ψ nt (alignedMaskPoly a)
    (alignedMaskPoly_ne a) 8 (alignedMaskPoly_degree a) A nz 0

/-- On either side piece the three excluded hyperplanes cost at most
three field squares for a nonconstant affine twist. -/
theorem segreSplitAligned_sideSum [Fintype k] (ψ : AddChar k ℂ) (nt : ψ≠1) (A : Vec k 3) (nz : A≠0) (c : k) :
    ‖∑ z : Vec k 3,if segreSideMask z then ψ (c+dot A z) else 0‖≤3*(residueSize k)^2 := by
  let H : Poly k 3 := X 0*(X 0+1)*X 2
  have nh : H≠0 := mul_ne_zero (mul_ne_zero (X_ne_zero _) (fun eq ↦ (one_ne_zero : (1:k)≠0)
    (by simpa using congrArg (eval (0 : Vec k 3)) eq))) (X_ne_zero _)
  have lin : (X 0+1 : Poly k 3).totalDegree≤1 := (totalDegree_add ..).trans (by simp)
  have quad : (X 0*(X 0+1) : Poly k 3).totalDegree≤2 := (totalDegree_mul ..).trans (Nat.add_le_add (by simp) lin)
  have deg : H.totalDegree≤3 := (totalDegree_mul ..).trans (Nat.add_le_add quad (show (X 2 : Poly k 3).totalDegree≤1 by simp))
  have eq (z : Vec k 3) : eval z H≠0 ↔ segreSideMask z := by simp [H,segreSideMask,and_assoc]
  simpa only [eq,Nat.cast_ofNat] using segreMaskedLinearSum ψ nt H nh 3 deg A nz c

end DimensionGrowth
