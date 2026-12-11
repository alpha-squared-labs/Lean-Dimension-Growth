/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.PolynomialPhases.PolynomialPhaseRootCycles
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.WeightsFromTraceGrowth
import Mathlib.Tactic

/-! Newton's identities relate finite Frobenius power traces to the
coefficients of the reverse characteristic polynomial, including the
singular and zero-dimensional cases. -/
@[expose] public noncomputable section
open Polynomial Finset
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] [IsAlgClosed K]

theorem dworkFiniteMatrix_newtonPower (M : Matrix I I K) (m : ℕ) :
    phaseNewtonPower (Fintype.card I) M.charpolyRev.coeff m=(M^m).trace := by
  classical
  let P := MonicDegreeEq.mk M.charpoly M.charpoly_monic M.charpoly_natDegree_eq_dim
  have rev : monicReverseCoeff P=M.charpolyRev.coeff := by
    funext i
    rw [←Matrix.reverse_charpoly,Polynomial.coeff_reverse,M.charpoly_natDegree_eq_dim]
    by_cases hi : i≤Fintype.card I
    · simp [monicReverseCoeff,P,hi,revAt_le hi,MonicDegreeEq.mk]
    · rw [revAt_eq_self_of_lt (lt_of_not_ge hi),coeff_eq_zero_of_natDegree_lt
          (by rw [M.charpoly_natDegree_eq_dim]; exact lt_of_not_ge hi)]
      simp [monicReverseCoeff,hi]
  let roots := M.charpoly.roots
  have split := IsAlgClosed.splits M.charpoly
  have number : roots.card=Fintype.card I := split.natDegree_eq_card_roots.symm.trans M.charpoly_natDegree_eq_dim
  let e := Fintype.equivFinOfCardEq (show Fintype.card roots=Fintype.card I by simpa using number)
  let x (i : Fin (Fintype.card I)) : K := (e.symm i : roots)
  have prod : P.val.map (RingHom.id K)=∏ i,(X-C (x i)) := calc
    _ = (roots.map (fun z ↦ X-C z)).prod := by simpa [P,roots] using split.eq_prod_roots_of_monic M.charpoly_monic
    _ = ∏ z : roots,(X-C (z:K)) := congrArg Multiset.prod
      (Multiset.map_univ roots (fun z ↦ (X-C z : Polynomial K))).symm
    _ = _ := (e.symm.prod_comp (fun z : roots ↦ X-C (z:K))).symm
  rw [←rev,←Matrix.trace_mulVecLin_eq,Matrix.mulVecLin_pow,Stacks.EtaleCohomology.trace_pow_eq_sum_roots_pow,
    Matrix.charpoly_mulVecLin]
  exact (phaseNewtonPower_eq_sum_roots (RingHom.id K) P x prod m).trans
    ((e.symm.sum_comp (fun z : roots ↦ (z:K)^m)).trans
      (congrArg Multiset.sum (Multiset.map_univ roots (fun z ↦ z^m))))

theorem dworkFiniteMatrix_newton (M : Matrix I I K) (n : ℕ) :
    (M^(n+1)).trace= -((n+1:ℕ):K)*M.charpolyRev.coeff (n+1)-
      ∑ i : Fin n,M.charpolyRev.coeff (n-i.val)*(M^(i.val+1)).trace := by
  simp only [←dworkFiniteMatrix_newtonPower]
  rw [phaseNewtonPower]

end DimensionGrowth.BettiPhaseGraph
