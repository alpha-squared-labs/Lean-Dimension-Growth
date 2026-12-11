/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Radicals.QuadricCylinderAllLevels
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricSignedSurfaceTrace
import TauCeti.Algebra.MvPolynomial.Degrees

/-! Free normal directions in the marked hyperplane. Completing the
square in the other normal gives a conic for each value of the free
coordinate, with both original endpoints retained. -/
public noncomputable section
open MvPolynomial Finset
open scoped Classical
set_option maxHeartbeats 550000
namespace DimensionGrowth

theorem quadricSignedLevelSum_binaryChart (D : ℕ) : ∃ (A : ℝ) (p : ℕ),0<A ∧
    ∀ (k : Type) [Field k] [Fintype k],p < ringChar k →
    ∀ (Q : Poly k 3) (P : Poly k 4),P.totalDegree≤D → ∀ (l m a b u d : k),l≠0 →
    (∀ y z w : k,eval ![y,z,w] Q=0 ↔ (l*z+m*y)^2=a*y^2+b) →
    ∀ (ψ : AddChar k ℂ),ψ≠1 → ‖quadricSignedLevelSum Q P u d ψ‖≤A*residueSize k^(3/2:ℝ) := by
  obtain ⟨A,p,ap,curve⟩ := quadricCylinder_allLevels D
  refine ⟨A,p,ap,?_⟩
  intro k _ _ high Q P deg l m a b u d nl cond ψ nt
  let Z (y x : k) := l⁻¹*(x-m*y)
  let h (t : Vec k 3) := if t 0≠0 ∧ eval t Q=0 ∧ t 0+u≠0 ∧ t 0+d≠0 then
    (quadraticChar k (t 0):ℂ)*ψ (eval (Fin.snoc t ((t 0)⁻¹)) P) else 0
  let E : (k × k × k) ≃ Vec k 3 := {
    toFun := fun t ↦ ![t.2.1,t.2.2,t.1]
    invFun := fun t ↦ (t 2,t 0,t 1)
    left_inv := by rintro ⟨_,_,_⟩;rfl
    right_inv := by intro v;funext i;fin_cases i <;> rfl }
  change ‖∑ t : Vec k 3,h t‖≤_
  rw [←E.sum_comp,Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  change ‖∑ w : k,∑ y : k,∑ z : k,h ![y,z,w]‖≤_
  have each (w : k) : ‖∑ y : k,∑ z : k,h ![y,z,w]‖≤A*Real.sqrt (residueSize k) := by
    let T : Fin 4 → Poly k 3 := ![X 1,C l⁻¹*(X 0-C m*X 1),C w,X 2]
    let P' := aeval T P
    have term (j : Fin 4) : (T j).totalDegree≤1 := by
      fin_cases j
      · simp [T]
      · apply (totalDegree_mul ..).trans
        simpa only [totalDegree_C,zero_add] using (totalDegree_sub ..).trans
          (max_le (totalDegree_X (R:=k) (0:Fin 3)).le ((totalDegree_mul ..).trans (by simp)))
      · simp [T]
      · simp [T]
    have degree : P'.totalDegree≤D := by
      have e := totalDegree_eval₂_C_comp_le (D:=1) P (RingHom.id k) (f:=T) (fun j _ ↦ term j)
      change (eval₂ C T P).totalDegree≤_
      exact (by simpa using e : (eval₂ C T P).totalDegree≤P.totalDegree).trans deg
    have val (y x : k) : eval ![x,y,y⁻¹] P'=eval (Fin.snoc ![y,Z y x,w] y⁻¹) P := by
      change aeval ![x,y,y⁻¹] (aeval T P)=_
      rw [comp_aeval_apply]
      have eq : (fun j ↦ aeval ![x,y,y⁻¹] (T j))=Fin.snoc ![y,Z y x,w] y⁻¹ := by
        have vec : Fin.snoc ![y,Z y x,w] y⁻¹=![y,Z y x,w,y⁻¹] := by funext i;fin_cases i <;> rfl
        rw [vec];funext j;fin_cases j <;> simp [T,Z]
      rw [eq];rfl
    have row (y : k) : (∑ z : k,h ![y,z,w])=∑ x : k,if (y≠0 ∧ (y+u≠0 ∧ y+d≠0)) ∧ x^2=a*y^2+b then
        (quadraticChar k y:ℂ)*ψ (eval ![x,y,y⁻¹] P') else 0 := by
      let τ : k≃k := {
        toFun := Z y
        invFun := fun z ↦ l*z+m*y
        left_inv := by intro x;dsimp [Z];field_simp;ring
        right_inv := by intro z;dsimp [Z];field_simp;ring }
      rw [←Equiv.sum_comp τ]
      apply sum_congr rfl
      intro x _
      have back : l*Z y x+m*y=x := τ.left_inv x
      have z := (cond y (Z y x) w).trans (by rw [back])
      change h ![y,Z y x,w]=_
      simp only [h,Matrix.cons_val_zero,z,val]
      split_ifs <;> tauto
    simp_rw [row]
    exact curve k high a b u d P' degree ψ nt
  exact (norm_sum_le ..).trans ((sum_le_sum (fun w _ ↦ each w)).trans_eq (by
    have qp : 0<residueSize k := Nat.cast_pos.mpr Fintype.card_pos
    rw [sum_const,card_univ,nsmul_eq_mul,show (3/2:ℝ)=1+1/2 by norm_num,
      Real.rpow_add qp,Real.rpow_one,←Real.sqrt_eq_rpow]
    change residueSize k*(A*Real.sqrt (residueSize k))=_
    ring))

end DimensionGrowth
