/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryFiniteLifts
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitRankTwoMixed
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SplitModels.DeterminantSplitZeroSpectrum
import Mathlib.Tactic

/-! At a rank-two projection centre, the determinant can vanish along
an entire frequency line. The displacement still cuts the attainable
lifts down to two whenever it is outside the centre's image plane. -/

public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k]

/-- The adjugate of any matrix contributed by an endpoint pair kills
its displacement, even when a scalar or an endpoint vanishes. -/
theorem sixTernary_attainableAdjugate (b r : k) (x p : Vec k 3) :
    (sixTernarySymmetric (-(b • sixTernarySquare x+r • sixTernarySquare (x+p)))).adjugate *ᵥ p=0 := by
  rw [map_neg,map_add,map_smul,map_smul,sixTernarySymmetric_square,sixTernarySymmetric_square]
  funext i
  fin_cases i <;> simp [adjugate_fin_three,mulVec,dotProduct,Fin.sum_univ_three,vecMulVec] <;> ring

private theorem adjugateRay (U N : Mat k 3) (p : Vec k 3) (i : Fin 3) (s : k) :
    ((U+s • N).adjugate *ᵥ p) i=
      (N.adjugate *ᵥ p) i*s^2+(((U+N).adjugate *ᵥ p) i-(U.adjugate *ᵥ p) i-(N.adjugate *ᵥ p) i)*s+
        (U.adjugate *ᵥ p) i := by
  fin_cases i <;> simp [adjugate_fin_three,mulVec,dotProduct,Fin.sum_univ_three] <;> ring

/-- At rank two the kernel of the adjugate is the original image plane. -/
theorem ternary_rankTwo_adjugateKernel (N : Mat k 3) (rank : N.rank=2) :
    N.mulVecLin.range=N.adjugate.mulVecLin.ker := by
  have singular : N.det=0 := (determinantSplit_singularRank _).mpr (by omega)
  have sub : N.mulVecLin.range≤N.adjugate.mulVecLin.ker := by
    rintro _ ⟨x,rfl⟩
    change N.adjugate *ᵥ (N *ᵥ x)=0
    rw [mulVec_mulVec,adjugate_mul,singular,zero_smul,zero_mulVec]
  have dims := N.adjugate.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,determinantSplit_adjugateRankTwo N rank,finrank_fin_fun] at dims
  exact Submodule.eq_of_le_of_finrank_eq sub (by rw [finrank_range_mulVecLin,rank]; omega)

/-- At every output frequency, including a line wholly contained in
the determinantal cubic, at most two attainable lifts remain when the
displacement is outside the rational image plane of the rank-two centre. -/
theorem fiveTernary_rankTwo_transverseLifts [Fintype k] (L : Vec k 6 →ₗ[k] Vec k 5)
    (c u : Vec k 6) (ker : L.ker=k ∙ c) (rank : (sixTernarySymmetric c).rank=2)
    (p : Vec k 3) (transverse : p∉(sixTernarySymmetric c).mulVecLin.range) :
    ∃ E : Finset (Vec k 6), E.card≤2 ∧ (∀ y∈E,L y=L u) ∧
      ∀ (b r : k) (x : Vec k 3), let z := -(b • sixTernarySquare x+r • sixTernarySquare (x+p))
        L z=L u → z∈E := by
  let U := sixTernarySymmetric u
  let N := sixTernarySymmetric c
  have outside : N.adjugate *ᵥ p≠0 := by
    rwa [ternary_rankTwo_adjugateKernel _ rank,LinearMap.mem_ker] at transverse
  obtain ⟨i,hi⟩ := Function.ne_iff.mp outside
  let a := (N.adjugate *ᵥ p) i
  let e := (U.adjugate *ᵥ p) i
  let d := ((U+N).adjugate *ᵥ p) i-e-a
  let P : Polynomial k := Polynomial.C a*Polynomial.X^2+Polynomial.C d*Polynomial.X+Polynomial.C e
  have deg : P.natDegree=2 := Polynomial.natDegree_quadratic (show a≠0 from hi)
  have proper : P≠0 := fun zero ↦ by simp [zero] at deg
  obtain ⟨E,card,read,cover⟩ := fiveTernary_polynomialLifts L c u ker p P proper (by
    intro b r x s eq
    have relation : U+s • N=sixTernarySymmetric (-(b • sixTernarySquare x+r • sixTernarySquare (x+p))) := by
      rw [eq,map_add,map_smul]
    have z := congrFun (sixTernary_attainableAdjugate b r x p) i
    rw [←relation,adjugateRay] at z
    simpa only [P,a,d,e,Pi.zero_apply,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
      using z)
  exact ⟨E,card.trans_eq deg,read,cover⟩

/-- Outside the centre plane the two scalar twists give the uniform
O(q) bound for every output covector. -/
theorem fiveTernary_rankTwo_transverseScalarBound :
    ∃ A : ℝ,0<A ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] (H : NormalForms k 3 5)
      (L : Vec k 6 →ₗ[k] Vec k 5) (c₀ u : Vec k 6), L.ker=k ∙ c₀ →
      (∀ x,L (sixTernarySquare x)=H.mapValue x) → (sixTernarySymmetric c₀).rank=2 →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ (c : Vec k 5) (p w : Vec k 3),
      p∉(sixTernarySymmetric c₀).mulVecLin.range →
      (dot c (H.mapValue p)+eval p H.residual≠0 ∨ dot c (L u)+dot w p≠0) →
      ‖ternaryScalarFibreSum ψ H.mapValue H.residual c p (L u) w‖≤A*residueSize k := by
  obtain ⟨A,pos,transfer⟩ := fiveTernary_finiteLifts_scalarBound
  refine ⟨2*A,by positivity,?_⟩
  intro k _ _ _ H L c₀ u ker values rank ψ nt c p w transverse off
  obtain ⟨E,card,read,cover⟩ := fiveTernary_rankTwo_transverseLifts L c₀ u ker rank p transverse
  exact (transfer k H L values ψ nt c p (L u) w E read cover off).trans
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card) (mul_nonneg pos.le (Nat.cast_nonneg _))).trans_eq
      (by change (2:ℝ)*(A*residueSize k)=2*A*residueSize k; ring))

end DimensionGrowth
