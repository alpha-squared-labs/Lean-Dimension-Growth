/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.Transforms.FourierSeparatingCoordinateRelations
import Mathlib.FieldTheory.SeparablyGenerated
public import TauCeti.Algebra.MvPolynomial.PDeriv

/-! Bounded equations with a nonzero partial derivative at a parameter
component's generic point in every positive characteristic. The pivot
coordinate can vary with the component. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

/-- Over a perfect field a relation of minimal degree has a simple
partial in some coordinate, including when the degree exceeds the
characteristic. The pivot need not be the first coordinate. -/
theorem exists_boundedRelation_nonzeroPartial {k F : Type} [Field k] [PerfectField k]
    [Field F] [Algebra k F] (p : ℕ) [CharP k p] [Fact p.Prime] {n D : ℕ}
    (x : Vec F n) (P : Poly k n) (nz : P ≠ 0) (deg : P.totalDegree ≤ D) (root : aeval x P = 0) :
    ∃ (Q : Poly k n) (j : Fin n), Q.totalDegree ≤ D ∧ aeval x Q = 0 ∧ aeval x (pderiv j Q) ≠ 0 := by
  classical
  let R (d : ℕ) := ∃ Q : Poly k n, Q ≠ 0 ∧ Q.totalDegree = d ∧ aeval x Q = 0
  have ex : ∃ d, R d := ⟨_,P,nz,rfl,root⟩
  obtain ⟨Q,nq,dq,van⟩ := Nat.find_spec ex
  have minQ (T : Poly k n) (nn : T ≠ 0) (zt : aeval x T = 0) : Q.totalDegree ≤ T.totalDegree :=
    dq.le.trans (Nat.find_min' ex ⟨T,nn,rfl,zt⟩)
  have hp : p.Prime := Fact.out
  have : ExpChar k p := .prime hp
  have : CharP F p := .of_ringHom_of_ne_zero (algebraMap k F) p hp.ne_zero
  obtain ⟨j,m,hm,nd⟩ := exists_mem_support_not_dvd_of_forall_totalDegree_le p hp (fun s hs ↦ by
    apply hs.map_of_injective_injective (frobeniusEquiv k p).symm (frobenius F p).toAddMonoidHom <;>
      simp [frobenius,Algebra.smul_def,mul_pow,← map_pow,frobeniusEquiv_symm_pow]) minQ nq van
  have positive : 0 < m j := Nat.pos_of_ne_zero (fun zero ↦ nd (zero ▸ dvd_zero p))
  let a := m - Finsupp.single j 1
  have eq : a + Finsupp.single j 1 = m := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr positive)
  have ord : a j+1 = m j := by simpa using DFunLike.congr_fun eq j
  have derivative : pderiv j Q ≠ 0 := by
    intro zero
    have coeff := congrArg (fun T : Poly k n ↦ T.coeff a) zero
    simp only [coeff_pderiv,eq,←Nat.cast_add_one,ord,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply] at coeff
    exact nd ((CharP.cast_eq_zero_iff k p _).mp ((mul_eq_zero.mp coeff).resolve_left (mem_support_iff.mp hm)))
  have pos : 0 < Q.totalDegree := positive.trans_le ((Finsupp.le_degree j m).trans (le_totalDegree hm))
  refine ⟨Q,j,(minQ P nz root).trans deg,van,fun zero ↦ ?_⟩
  have le := (minQ _ derivative zero).trans (totalDegree_pderiv_le j Q)
  omega

end DimensionGrowth
