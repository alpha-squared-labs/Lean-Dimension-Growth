/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOddTorusCentreSum

/-! An original product level y z = μ at an odd regular centre is
sliced into torus curves after fixing the third normal coordinate. -/

public noncomputable section
open Matrix MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth

theorem quadricOddTorus_productLevelSum (N : ℕ) :
    ∃ (A : ℝ) (p₀ : ℕ),0<A ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ (F : Poly k (N+3)) (M : Mat k N), M.IsSymm → Odd M.rank →
      ∀ (B : Fin N → Poly k 3), (∀ i,(B i).IsHomogeneous 2) → ∀ (C : Poly k 3), C.IsHomogeneous 3 →
      (∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun u ↦ eval u C) x t) →
      ∀ (σ : k),σ≠0 → ∀ (v : Vec k N) (l : Vec k 3) (u w μ : k),
      (∀ t : Vec k 3,v+σ • quadricZeroCentreOutputs B t∈M.mulVecLin.range ↔ t 0*t 1=μ) →
      ∀ (ψ : AddChar k ℂ),ψ≠1 →
      ‖∑ t : Vec k 3,if t 0≠0 ∧ (t 0+u≠0 ∧ t 0+w≠0) then quadricCentredRay F ψ σ v l t else 0‖≤
        A*residueSize k^((N:ℝ)-M.rank/2+3/2) := by
  obtain ⟨A,p,ap,curve⟩ := quadricOddTorus_centreSum N
  refine ⟨A,max p 2,ap,?_⟩
  intro k _ _ char F M sym parity B bh C ch model σ ns v l u w μ compat ψ nt
  have odd : ringChar k≠2 := by omega
  let q := residueSize k
  let α := (N:ℝ)-M.rank/2+1/2
  let mask (y : k) := y≠0 ∧ (y+u≠0 ∧ y+w≠0)
  let f (t : Vec k 3) := if mask (t 0) then quadricCentredRay F ψ σ v l t else 0
  let T (z : k) : Fin 3 → Poly k 2 := ![X 0,MvPolynomial.C μ*X 1,MvPolynomial.C z]
  let t (z y : k) : Vec k 3 := ![y,μ/y,z]
  have first (z : k) : T z 0=X 0 := rfl
  have deg (z : k) (i : Fin 3) : (T z i).totalDegree≤1 := by
    fin_cases i
    · simp [T]
    · exact (totalDegree_mul ..).trans (by simp)
    · simp [T]
  have value (z y : k) : (fun i ↦ eval ![y,y⁻¹] (T z i))=t z y := by
    funext i
    fin_cases i <;> simp [T,t,div_eq_mul_inv]
  have live (z y : k) (ny : y≠0) : v+σ • quadricZeroCentreOutputs B (t z y)∈M.mulVecLin.range := by
    apply (compat _).mpr
    change y*(μ/y)=μ
    field_simp
  have line (z : k) : ‖∑ y : k, f (t z y)‖≤A*q^α := by
    have bound := curve k ((le_max_left ..).trans_lt char) F M sym parity B bh C ch model σ ns v l u w (T z)
      (deg z) (first z) (fun y ny ↦ by dsimp only; rw [value z y]; exact live z y ny) ψ nt
    dsimp only at bound
    simp_rw [value] at bound
    exact bound
  let E : (k × k × k) ≃ Vec k 3 := {
    toFun := fun a ↦ ![a.2.1,a.2.2,a.1]
    invFun := fun t ↦ (t 2,t 0,t 1)
    left_inv := by rintro ⟨a,b,c⟩; rfl
    right_inv := by intro t;funext i;fin_cases i <;> rfl }
  have middle (z y : k) : (∑ x : k, f ![y,x,z])=f (t z y) := by
    by_cases on : mask y
    · have term (x : k) : f ![y,x,z]=(if x=μ/y then f (t z y) else 0) := by
        by_cases hit : x=μ/y
        · subst x
          simp [t]
        · rw [ite_eq_right hit]
          change (if mask y then quadricCentredRay F ψ σ v l ![y,x,z] else 0)=0
          rw [ite_eq_left on]
          apply quadricCentredRay_vanish_of_incompatible F M sym B _ model ψ nt odd σ ns v l ![y,x,z] on.1
          intro member
          apply hit
          exact (eq_div_iff on.1).mpr ((mul_comm x y).trans ((compat _).mp member))
      simp_rw [term]
      simp
    · simp [f,t,on]
  change ‖∑ z : Vec k 3, f z‖≤_
  rw [←E.sum_comp,Fintype.sum_prod_type]
  have sumEq (z : k) : (∑ a : k × k,f (E (z,a)))=∑ y : k,f (t z y) := by
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro y _
    exact middle z y
  simp_rw [sumEq]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _ : k,A*q^α := sum_le_sum (fun z _ ↦ line z)
    _ = A*q^((N:ℝ)-M.rank/2+3/2) := by
      have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
      have scale : q^(α+1)=q^α*q := by rw [Real.rpow_add qp α (1:ℝ),Real.rpow_one]
      rw [sum_const,Finset.card_univ,nsmul_eq_mul,show (Fintype.card k:ℝ)=q from rfl,
        show (N:ℝ)-M.rank/2+3/2=α+1 by dsimp only [α]; ring,scale]
      ring

end DimensionGrowth
