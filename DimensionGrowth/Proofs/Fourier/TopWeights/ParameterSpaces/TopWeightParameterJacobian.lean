/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightSeparatingParameterRelations
public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierComponentJacobianCut

/-! A bounded Jacobian minor on each parameter component, with pivots
chosen successively so no characteristic threshold is necessary. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k F : Type} [Field k] [Field F] [Algebra k F] {n r D : ℕ} (x : Vec F n)

private theorem triangularParameterEquations
    (relation : ∀ a : Fin (r+1) ↪ Fin n, ∃ (Q : Poly k (r+1)) (j : Fin (r+1)),
      Q.totalDegree ≤ D ∧ aeval (x ∘ a) Q = 0 ∧ aeval (x ∘ a) (pderiv j Q) ≠ 0)
    (s : ℕ) (v : Fin (r+s) ↪ Fin n) :
    ∃ (g : Fin s → Poly k n) (c : Fin s ↪ Fin n),
      (∀ i, (g i).totalDegree ≤ D ∧ aeval x (g i) = 0 ∧
        (∀ j ∈ (g i).vars, j ∈ Set.range v) ∧ c i ∈ Set.range v ∧
        aeval x (pderiv (c i) (g i)) ≠ 0) ∧
      ∀ i j, i < j → pderiv (c i) (g j) = 0 := by
  induction s with
  | zero =>
    exact ⟨Fin.elim0,⟨Fin.elim0,fun i ↦ i.elim0⟩,fun i ↦ i.elim0,fun i ↦ i.elim0⟩
  | succ s ih =>
    let take := Fin.castLEEmb (by omega : r+1 ≤ r+(s+1))
    let a := take.trans v
    obtain ⟨Q,j,deg,root,der⟩ := relation a
    let t := take j
    let rest := t.succAboveEmb.trans v
    obtain ⟨g,c,ok,tri⟩ := ih rest
    have sub : Set.range rest ⊆ Set.range v := by rintro _ ⟨u,rfl⟩; exact ⟨_,rfl⟩
    have absent : v t ∉ Set.range rest := by
      rintro ⟨u,eq⟩
      exact t.succAbove_ne u (v.injective eq)
    have fresh : v t ∉ Set.range c := by rintro ⟨i,eq⟩; exact absent (eq ▸ (ok i).2.2.2.1)
    let pivot : Fin (s+1) ↪ Fin n := ⟨Fin.cons (v t) c,Fin.cons_injective_of_injective fresh c.injective⟩
    let head := rename a Q
    refine ⟨Fin.cons head g,pivot,?_,?_⟩
    · intro i
      cases i using Fin.cases with
      | zero =>
        change head.totalDegree ≤ D ∧ aeval x head = 0 ∧ _ ∧ v t ∈ Set.range v ∧ aeval x (pderiv (v t) head) ≠ 0
        refine ⟨(totalDegree_rename_le ..).trans deg,by simpa [head,aeval_rename] using root,?_,⟨t,rfl⟩,?_⟩
        · intro l hl
          obtain ⟨u,_,rfl⟩ := mem_vars_rename a Q hl
          exact ⟨take u,rfl⟩
        · change aeval x (pderiv (a j) (rename a Q)) ≠ 0
          rwa [pderiv_rename a.injective j Q,aeval_rename]
      | succ i =>
        exact ⟨(ok i).1,(ok i).2.1,fun j h ↦ sub ((ok i).2.2.1 j h),sub (ok i).2.2.2.1,(ok i).2.2.2.2⟩
    · intro i j lt
      cases j using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ lt).elim
      | succ j =>
        cases i using Fin.cases with
        | zero => exact pderiv_eq_zero_of_notMem_vars (fun h ↦ absent ((ok j).2.2.1 _ h))
        | succ i => exact tri i j (Fin.succ_lt_succ_iff.mp lt)

/-- Given bounded coordinate-elimination relations, one can choose
`n-r` equations with independent differentials at the specified point.
The Jacobian determinant has degree at most `(n-r)*D`. -/
theorem boundedParameterJacobian [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {S : Set (Vec k n)} (rel : coordinateRelations S (r+1) D)
    (vanish : ∀ f ∈ vanishingIdeal k S, aeval x f = 0) (rn : r ≤ n) :
    ∃ (g : Fin (n-r) → Poly k n) (c : Fin (n-r) ↪ Fin n),
      (∀ i, aeval x (g i) = 0) ∧ (Marmon.jacobianMinor g c).totalDegree ≤ (n-r)*D ∧
      aeval x (Marmon.jacobianMinor g c) ≠ 0 := by
  have eqs (a : Fin (r+1) ↪ Fin n) : ∃ (Q : Poly k (r+1)) (j : Fin (r+1)),
      Q.totalDegree ≤ D ∧ aeval (x ∘ a) Q = 0 ∧ aeval (x ∘ a) (pderiv j Q) ≠ 0 := by
    obtain ⟨P,nz,degree,eq⟩ := rel a
    have root : aeval (x ∘ a) P = 0 := by
      rw [← aeval_rename]
      exact vanish _ (fun z hz ↦ (eval_rename ..).trans (eq z hz))
    exact exists_boundedRelation_nonzeroPartial p (x ∘ a) P nz degree root
  let v := (finCongr (show r+(n-r) = n by omega)).toEmbedding
  obtain ⟨g,c,rows,tri⟩ := triangularParameterEquations x eqs (n-r) v
  let M := Matrix.of (fun i j ↦ pderiv (c i) (g j))
  have triangular : M.IsLowerTriangular := fun {_ _} lt ↦ tri _ _ lt
  have det : Marmon.jacobianMinor g c = ∏ i, pderiv (c i) (g i) := Matrix.det_of_isLowerTriangular M triangular
  refine ⟨g,c,fun i ↦ (rows i).2.1,?_,?_⟩
  · rw [det]
    apply (totalDegree_finsetProd ..).trans
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ ↦
      (totalDegree_pderiv_le (c i) (g i)).trans ((Nat.sub_le ..).trans (rows i).1))
  · rw [det,map_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ ↦ (rows i).2.2.2.2)

end DimensionGrowth
