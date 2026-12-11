/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOddTorusCentreSum

/-! Odd tangential rank on a union of parallel normal lines where the
first normal coordinate varies freely. The Kummer character supplies
square-root cancellation on each compatible line, with both original
endpoint omissions. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth

theorem quadricOddTorus_binaryLevelSum (N : ℕ) :
    ∃ (A : ℝ) (p₀ : ℕ),0<A ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ (F : Poly k (N+3)) (M : Mat k N),M.IsSymm → Odd M.rank →
      ∀ (B : Fin N → Poly k 3),(∀ i,(B i).IsHomogeneous 2) → ∀ (c : Poly k 3),c.IsHomogeneous 3 →
      (∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun u ↦ eval u c) x t) →
      ∀ (σ : k),σ≠0 → ∀ (v : Vec k N) (l : Vec k 3) (u w : k) (Y : Finset (Vec k 2)),Y.card≤2*Fintype.card k →
      (∀ t : Vec k 3,v+σ • quadricZeroCentreOutputs B t∈M.mulVecLin.range ↔ Fin.tail t∈Y) →
      ∀ (ψ : AddChar k ℂ),ψ≠1 →
      ‖∑ t : Vec k 3,if t 0≠0 ∧ (t 0+u≠0 ∧ t 0+w≠0) then quadricCentredRay F ψ σ v l t else 0‖≤
        A*residueSize k^((N:ℝ)-M.rank/2+3/2) := by
  obtain ⟨A,p,ap,curve⟩ := quadricOddTorus_centreSum N
  refine ⟨2*A,max p 2,by positivity,?_⟩
  intro k _ _ char F M sym parity B bh c ch model σ ns v l u w Y count compat ψ nt
  let q := residueSize k
  let α := (N:ℝ)-M.rank/2+1/2
  let mask (y : k) := y≠0 ∧ (y+u≠0 ∧ y+w≠0)
  let f (t : Vec k 3) := if mask (t 0) then quadricCentredRay F ψ σ v l t else 0
  let T (z : Vec k 2) : Fin 3 → Poly k 2 := ![X 0,C (z 0),C (z 1)]
  have degree (z : Vec k 2) (i : Fin 3) : (T z i).totalDegree≤1 := by fin_cases i <;> simp [T]
  have value (z : Vec k 2) (y : k) : (fun i ↦ eval ![y,y⁻¹] (T z i))=Fin.cons y z := by
    funext i;fin_cases i <;> simp [T];rfl
  let row (z : Vec k 2) := ∑ y : k,f (Fin.cons y z)
  have bound (z : Vec k 2) (mem : z∈Y) : ‖row z‖≤A*q^α := by
    have line := curve k ((le_max_left ..).trans_lt char) F M sym parity B bh c ch model σ ns v l u w (T z)
      (degree z) rfl (fun y _ ↦ by dsimp only; rw [value,compat,Fin.tail_cons]; exact mem) ψ nt
    dsimp only at line
    simp_rw [value] at line
    exact line
  have vanish (z : Vec k 2) (miss : z∉Y) : row z=0 := by
    apply sum_eq_zero
    intro y _
    by_cases keep : mask y
    · change (if mask y then _ else 0)=0
      rw [ite_eq_left keep]
      apply quadricCentredRay_vanish_of_incompatible F M sym B _ model ψ nt (by omega) σ ns v l (Fin.cons y z) keep.1
      intro hit
      apply miss
      simpa only [Fin.tail_cons] using (compat _).mp hit
    · exact ite_eq_right keep
  let E : (Vec k 2 × k) ≃ Vec k 3 := {
    toFun := fun p ↦ Fin.cons p.2 p.1
    invFun := fun t ↦ (Fin.tail t,t 0)
    left_inv := by rintro ⟨z,y⟩;simp
    right_inv := fun _ ↦ Fin.cons_self_tail _ }
  change ‖∑ t : Vec k 3,f t‖≤_
  rw [←E.sum_comp,Fintype.sum_prod_type]
  change ‖∑ z : Vec k 2,row z‖≤_
  rw [←sum_subset (subset_univ Y) (fun z _ miss ↦ vanish z miss)]
  have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  have scale : q^(α+1)=q^α*q := by rw [Real.rpow_add qp α (1:ℝ),Real.rpow_one]
  calc
    _ ≤ ∑ _ ∈ Y,A*q^α := (norm_sum_le ..).trans (sum_le_sum fun z mem ↦ bound z mem)
    _ ≤ (2*q)*(A*q^α) := by
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg ap.le (Real.rpow_nonneg qp.le _))
      change (Y.card:ℝ)≤2*(Fintype.card k:ℝ)
      exact_mod_cast count
    _ = _ := by rw [show (N:ℝ)-M.rank/2+3/2=α+1 by dsimp only [α];ring,scale];ring

end DimensionGrowth
