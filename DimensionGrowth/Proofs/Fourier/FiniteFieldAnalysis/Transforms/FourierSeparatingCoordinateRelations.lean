/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierCoordinateDegree
import all DimensionGrowth.Proofs.Fourier.TopDegreeTwists.PlaneSections.TopTwistPlaneUnramifiedChart

/-! Bounded elimination relations for the original coordinates of a component.
Minimizing total degree gives a relation whose partial derivative is nonzero
at the generic point, without first bounding any denominators. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k F : Type} [Field k] [Field F] [Algebra k F] {n r D : ℕ}

/-- A bounded relation at a point with independent trailing coordinates has
a simple root in its first coordinate in characteristic larger than its degree. -/
theorem exists_simpleCoordinateRelation (u : F) (y : Fin r → F) (ind : AlgebraicIndependent k y)
    (P : Poly k (r+1)) (nz : P ≠ 0) (deg : P.totalDegree ≤ D) (large : D < ringChar k)
    (root : aeval (Fin.cons u y) P = 0) :
    ∃ Q : Poly k (r+1), Q.totalDegree ≤ D ∧ aeval (Fin.cons u y) Q = 0 ∧
      aeval (Fin.cons u y) (pderiv 0 Q) ≠ 0 := by
  classical
  let R (d : ℕ) := ∃ Q : Poly k (r+1), Q ≠ 0 ∧ Q.totalDegree = d ∧ aeval (Fin.cons u y) Q = 0
  have ex : ∃ d, R d := ⟨_,P,nz,rfl,root⟩
  obtain ⟨Q,q0,qd,qr⟩ := Nat.find_spec ex
  have small : Q.totalDegree ≤ D := qd.le.trans ((Nat.find_min' ex ⟨P,nz,rfl,root⟩).trans deg)
  have appear : 0 ∈ Q.vars := by
    by_contra missing
    have subset : (Q.vars : Set (Fin (r+1))) ⊆ Set.range Fin.succ := by
      intro i hi
      exact Fin.cases (fun h ↦ (missing h).elim) (fun j _ ↦ ⟨j,rfl⟩) i hi
    obtain ⟨H,h⟩ := exists_rename_eq_of_vars_subset_range Q Fin.succ (Fin.succ_injective r) subset
    have val : aeval y H = 0 := by simpa [← h,aeval_rename,Function.comp_def] using qr
    have zero : H = 0 := ind (by simpa using val)
    exact q0 (by simpa [zero] using h.symm)
  have der : pderiv 0 Q ≠ 0 := fun z ↦ absent_of_zero_partial Q 0 (small.trans_lt large) z appear
  have pos : 0 < Q.totalDegree := by
    have h := (mem_vars_iff_degreeOf_ne_zero.mp appear).bot_lt
    exact h.trans_le (degreeOf_le_totalDegree _ _)
  refine ⟨Q,small,qr,fun van ↦ ?_⟩
  have low := totalDegree_pderiv_le 0 Q
  exact (Nat.find_min ex (show (pderiv 0 Q).totalDegree < Nat.find ex by omega)) ⟨_,der,rfl,van⟩

/-- One bound applies to every component of every original constructible
presentation and every choice of independent coordinate projection. -/
theorem uniform_simpleCoordinateRelations (b n r : ℕ) :
    ∃ D : ℕ, ∀ (k F : Type) [Field k] [IsAlgClosed k] [Field F] [Algebra k F],
      D < ringChar k → ∀ (S : Set (Vec k n)), complexity S b → dimAtMost S r →
      ∀ (x : Fin n → F), (∀ g ∈ vanishingIdeal k S, aeval x g = 0) →
      ∀ a : Fin r → Fin n, AlgebraicIndependent k (x ∘ a) → ∀ j : Fin n,
      ∃ Q : Poly k (r+1), Q.totalDegree ≤ D ∧ aeval (x ∘ Fin.cons j a) Q = 0 ∧
        aeval (x ∘ Fin.cons j a) (pderiv 0 Q) ≠ 0 := by
  obtain ⟨D,relations⟩ := uniform_coordinate_relations b n (r+1)
  refine ⟨D,fun k F _ _ _ _ large S size dim x vanish a ind j ↦ ?_⟩
  obtain ⟨P,nz,deg,z⟩ := relations k S r size dim (by omega) (Fin.cons j a)
  have root : aeval (x ∘ Fin.cons j a) P = 0 := by
    rw [← aeval_rename]
    exact vanish _ (fun v hv ↦ (eval_rename ..).trans (z v hv))
  have reindex : x ∘ Fin.cons j a = Fin.cons (x j) (x ∘ a) := by
    funext i
    cases i using Fin.cases <;> simp [Function.comp_def]
  rw [reindex] at root ⊢
  exact exists_simpleCoordinateRelation (x j) (x ∘ a) ind P nz deg large root

end DimensionGrowth.Fourier
