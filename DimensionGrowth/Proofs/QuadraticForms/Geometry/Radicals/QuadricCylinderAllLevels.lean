/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Radicals.QuadricCylinderSignedCurve
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.SignedLaurentEndpointLine
import all DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalOddPlane

/-! Uniform signed traces on all the conics x²=a y²+b. The singular
levels split into at most two rational affine lines on the marked open. -/
public noncomputable section
open MvPolynomial Finset
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace DimensionGrowth
variable {k : Type} [Field k] [Fintype k]

private theorem cylinder_squares (odd : ringChar k≠2) (a : k) :
    (univ.filter fun x : k ↦ x^2=a).card≤2 := by
  have c : ((univ.filter fun x : k ↦ x^2=a).card:ℤ)=quadraticChar k a+1 := by
    simpa only [Set.toFinset_ofPred] using quadraticChar_card_sqrts odd a
  rcases quadraticChar_isQuadratic k a with h|h|h <;> omega

private theorem cylinder_line (D : ℕ) : ∃ (A : ℝ) (p : ℕ),0 < A ∧
    ∀ (k : Type) [Field k] [Fintype k],p < ringChar k → ∀ (P : Poly k 3),P.totalDegree≤D →
    ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ (m c u d : k),
    ‖∑ y : k,if y≠0 ∧ (y+u≠0 ∧ y+d≠0) then
      (quadraticChar k y:ℂ)*ψ (eval ![m*y+c,y,y⁻¹] P) else 0‖≤A*Real.sqrt (residueSize k) := by
  obtain ⟨A,p,ap,bound⟩ := signedLaurent_endpointLine D
  refine ⟨A,p,ap,?_⟩
  intro k _ _ char P deg ψ nt m c u d
  let j : Fin 3 → Fin 4 := ![2,0,3]
  have r := bound k char ψ nt (rename j P) ((totalDegree_rename_le ..).trans deg) 0 m 0 c u d
  have values (y : k) : ![y,0*y,m*y+0*y⁻¹+c,y⁻¹] ∘ j=![m*y+c,y,y⁻¹] := by
    funext i;fin_cases i <;> simp [j]
  simpa only [eval_rename,values] using r

theorem quadricCylinder_allLevels (D : ℕ) : ∃ (A : ℝ) (p : ℕ),0 < A ∧
    ∀ (k : Type) [Field k] [Fintype k],p < ringChar k → ∀ (a b u d : k),
    ∀ (P : Poly k 3),P.totalDegree≤D → ∀ (ψ : AddChar k ℂ),ψ≠1 →
    ‖∑ y : k,∑ x : k,if (y≠0 ∧ (y+u≠0 ∧ y+d≠0)) ∧ x^2=a*y^2+b then
      (quadraticChar k y:ℂ)*ψ (eval ![x,y,y⁻¹] P) else 0‖≤A*Real.sqrt (residueSize k) := by
  obtain ⟨A,p,ap,smooth⟩ := quadricCylinder_signedCurve D
  obtain ⟨B,q,bp,line⟩ := cylinder_line D
  let K := max (A+4) (2*B)
  have kp : 0 < K := (by linarith : 0 < A+4).trans_le (le_max_left ..)
  refine ⟨K,max (max p q) 2,kp,?_⟩
  intro k _ _ char a b u d P deg ψ nt
  let S := Real.sqrt (residueSize k)
  let G (x y : k) := (quadraticChar k y:ℂ)*ψ (eval ![x,y,y⁻¹] P)
  let keep (y : k) := y≠0 ∧ (y+u≠0 ∧ y+d≠0)
  have one : 1≤S := Real.one_le_sqrt.mpr (by dsimp [residueSize];exact_mod_cast Fintype.card_pos (α:=k))
  have nn : 0≤S := zero_le_one.trans one
  change ‖∑ y : k,∑ x : k,if keep y ∧ x^2=a*y^2+b then G x y else 0‖≤K*S
  by_cases z : a=0 ∨ b=0
  · let c (y : k) := if a=0 then 1 else y
    let r := if a=0 then b else a
    let Y := univ.filter fun s : k ↦ s^2=r
    have cnt : Y.card≤2 := cylinder_squares (by omega) r
    have swap (y : k) : (∑ x : k,if keep y ∧ x^2=a*y^2+b then G x y else 0)=
        ∑ s∈Y,if keep y then G (c y*s) y else 0 := by
      by_cases hit : keep y
      · have nc : c y≠0 := by by_cases az : a=0 <;> simp [c,az,hit.1]
        let E := Equiv.mulLeft₀ (c y) nc
        rw [←Equiv.sum_comp E,show Y=univ.filter (fun s : k ↦ s^2=r) from rfl,sum_filter]
        apply sum_congr rfl
        intro s _
        have eq : (c y*s)^2=a*y^2+b ↔ s^2=r := by
          rcases z with az|bz
          · simp [c,r,az]
          · by_cases az : a=0
            · simp [c,r,az]
            simp only [c,r,az,ite_false,bz,add_zero,mul_pow]
            rw [mul_comm a,mul_right_inj' (pow_ne_zero 2 hit.1)]
        change (if keep y ∧ (c y*s)^2=a*y^2+b then _ else _)=(if s^2=r then _ else _)
        simp [hit,eq,E]
      · simp [hit]
    simp_rw [swap]
    rw [sum_comm]
    have lines (s : k) : ‖∑ y : k,if keep y then G (c y*s) y else 0‖≤B*S := by
      by_cases az : a=0
      · simpa [keep,G,c,az] using line k (by omega) P deg ψ nt 0 s u d
      · simpa [keep,G,c,az,mul_comm s] using line k (by omega) P deg ψ nt s 0 u d
    exact (norm_sum_le ..).trans ((sum_le_sum (fun s _ ↦ lines s)).trans (by
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (show (Y.card:ℝ)≤2 by exact_mod_cast cnt) (mul_nonneg bp.le nn)).trans
        (by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right (le_max_right ..) nn)))
  · let f (y : k) := ∑ x : k,(quadraticChar k y:ℂ)*(if x^2=a*y^2+b ∧ y≠0 then ψ (eval ![x,y,y⁻¹] P) else 0)
    have full : ‖∑ y : k,f y‖≤A*S := by
      change ‖∑ y : k,∑ x : k,_‖≤_
      rw [sum_comm]
      exact smooth k (by omega) a b (fun h ↦ z (Or.inl h)) (fun h ↦ z (Or.inr h)) P deg ψ nt
    have amp (y : k) : ‖f y‖≤2 := by
      apply (norm_sum_le ..).trans
      calc
        _ ≤ ∑ x : k,if x^2=a*y^2+b then (1:ℝ) else 0 := by
          apply sum_le_sum
          intro x _
          by_cases root : x^2=a*y^2+b <;> by_cases ny : y=0 <;>
            rcases quadraticChar_isQuadratic k y with chi|chi|chi <;> simp [root,ny,chi] <;> split_ifs <;> norm_num
        _ ≤ 2 := by rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one];exact_mod_cast cylinder_squares (k:=k) (by omega) (a*y^2+b)
    let e : Vec k 2 := Pi.single 0 1
    let us : Vec k 2 := Pi.single 0 u
    let ds : Vec k 2 := Pi.single 0 d
    have cut := MovingRadical.maskedScale (isHomogeneous_X k (0:Fin 2)) e us ds f _ 2 (by norm_num) amp full (mul_nonneg ap.le nn)
    have eq (y : k) : (if eval (y • e+us) (X 0)≠0 ∧ eval (y • e+ds) (X 0)≠0 then f y else 0)=
        ∑ x : k,if keep y ∧ x^2=a*y^2+b then G x y else 0 := by
      by_cases mask : y+u≠0 ∧ y+d≠0
      · simp only [e,us,ds,eval_X,Pi.add_apply,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one,f]
        rw [ite_eq_left mask]
        apply sum_congr rfl
        intro x _
        by_cases root : x^2=a*y^2+b <;> by_cases ny : y=0 <;> simp [keep,mask,G,ny,root]
      · simp [keep,mask,e,us,ds]
    simp_rw [eq] at cut
    exact cut.trans ((by push_cast; nlinarith : A*S+2*(1:ℕ)*2≤(A+4)*S).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) nn))

end DimensionGrowth
