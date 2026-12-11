/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantRankTwoEquations
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantRankTwoSandwich
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantOneSidedIncidence
import DimensionGrowth.Proofs.Algebra.Polynomials.PowerSubstitution
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages

/-! Each rank-two subrow meets a frequency line in at most four points
unless every geometric parameter passes its test. The direction of
such a line obeys the same test. -/

public noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k]

theorem determinantRankTwo_finiteParameters {T : Type} (S : Finset T) (f : T → k) (inj : Function.Injective f)
    (s : Bool) (H A N : Mat k 3) (hits : ∀ t∈S,determinantRankTwoTest s H (A+f t • N))
    (some : ∃ t : k, ¬determinantRankTwoTest s H (A+t • N)) : S.card≤4 := by
  obtain ⟨u,miss⟩ := some
  rw [determinantRankTwoTest_iff,not_forall] at miss
  obtain ⟨i,found⟩ := miss
  let B : Mat (Poly k 1) 3 := Matrix.of fun a b ↦ C (A a b)+X (0 : Fin 1)*C (N a b)
  let P := determinantRankTwoEquation (H.map (C : k →+* Poly k 1)) B s i
  have degree : P.totalDegree≤4 := by
    apply determinantRankTwoEquation_degree
    · intro a b; simp [Matrix.map_apply]
    · intro a b
      apply (totalDegree_add ..).trans (max_le (by simp) ?_)
      exact (totalDegree_mul ..).trans (by simp)
  let q := powerSubstitution 1 P
  have cap : q.natDegree≤4 :=
    (show q.natDegree≤P.totalDegree from by simpa using powerSubstitution_degree (by decide : 1≤1) P).trans degree
  have val (t : k) : q.eval t=determinantRankTwoEquation H (A+t • N) s i := by
    change (powerSubstitution 1 P).eval t=_
    rw [powerSubstitution_eval,show (fun i : Fin 1 ↦ t^(1:ℕ)^i.val)=(fun _ ↦ t) by simp,
      show P=determinantRankTwoEquation _ _ s i from rfl,determinantRankTwoEquation_map]
    congr 1
    · ext a b; exact eval_C ..
    · ext a b; simp [B,Matrix.map_apply]
  have nz : q≠0 := fun eq ↦ found ((val u).symm.trans (by simp [eq]))
  apply le_trans _ ((Multiset.toFinset_card_le q.roots).trans (q.card_roots'.trans cap))
  apply Finset.card_le_card_of_injOn f _ inj.injOn
  intro t mem
  apply Multiset.mem_toFinset.mpr
  apply (Polynomial.mem_roots nz).mpr
  exact (val (f t)).trans ((determinantRankTwoTest_iff ..).mp (hits t mem) i)

theorem determinantRankTwo_direction [Infinite k] (s : Bool) (H A N : Mat k 3)
    (dense : ∀ t : k,determinantRankTwoTest s H (A+t • N)) : determinantRankTwoTest s H N := by
  by_contra wrong
  let g := Infinite.natEmbedding k
  let f (i : Fin 5) := g (i.val+1)-g 0
  have inj : Function.Injective f := by
    intro a b eq
    have same := congrArg (·+g 0) eq
    simp only [f,sub_add_cancel] at same
    exact Fin.ext (Nat.add_right_cancel (g.injective same))
  have hits (i : Fin 5) : determinantRankTwoTest s H (N+f i • A) := by
    have nz : f i≠0 := fun z ↦ Nat.succ_ne_zero i.val (g.injective (sub_eq_zero.mp z))
    let B := A+(f i)⁻¹ • N
    have scale : N+f i • A=f i • B := by
      rw [show B=A+(f i)⁻¹ • N from rfl,smul_add,smul_smul,mul_inv_cancel₀ nz,one_smul,add_comm]
    rw [scale]
    have base := dense (f i)⁻¹
    cases s with
    | true =>
      obtain ⟨c,eq⟩ := base
      refine ⟨f i*c,?_⟩
      rw [Matrix.mul_smul,Matrix.smul_mul,show H*B*H=c • H from eq,smul_smul]
    | false =>
      obtain ⟨low,trace⟩ := base
      change ((f i • B)*H).rank≤1 ∧ ((f i • B)*H).trace=0
      rw [Matrix.smul_mul,Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero nz),
        trace_smul,show (B*H).trace=0 from trace,smul_zero]
      exact ⟨low,rfl⟩
  have cap := determinantRankTwo_finiteParameters Finset.univ f inj s H N A (fun i _ ↦ hits i)
    ⟨0,by simpa only [zero_smul,add_zero] using wrong⟩
  exact (by decide : ¬5≤4) (by simpa only [Finset.card_univ,Fintype.card_fin] using cap)

theorem determinantRankTwo_denseDirection [IsAlgClosed k] [NeZero (2:k)] (s : Bool) (H A N : Mat k 3)
    (rank : H.rank=2) (high : 2≤N.rank) (trace : (N*H).trace=0)
    (dense : ∀ t : k,determinantRankTwoTest s H (A+t • N)) :
    (N*H).rank=1 ∧ (s=true → H*(N*H)=0) := by
  have dir := determinantRankTwo_direction s H A N dense
  cases s with
  | true =>
    have pair := determinantRankTwo_scalarDirection H N rank high trace dir
    exact ⟨pair.1,fun _ ↦ (Matrix.mul_assoc ..).symm.trans pair.2⟩
  | false =>
    have low := dir.1
    have nz : N*H≠0 := by
      intro nil
      have dim := Matrix.rank_add_rank_le_card_of_mul_eq_zero nil
      rw [Fintype.card_fin,rank] at dim
      omega
    exact ⟨by by_contra wrong; exact nz ((determinantFrame_rankLtOne _).mp (by omega)),by simp⟩

theorem determinantRankTwo_rankComplexity (n : ℕ) : ∃ b, ∀ (k : Type) [Field k]
    (H : Vec k n →ₗ[k] Mat k 3), complexity {z | (H z).rank=2} b := by
  obtain ⟨r,rank⟩ := determinantFrame_rankLtComplexity n 3 1
  obtain ⟨t,low⟩ := determinantFrame_rankLtComplexity n 2 1
  obtain ⟨u,high⟩ := constructibleComplement_bound n t
  refine ⟨r+u+r*u,?_⟩
  intro k _ H
  have d : complexity {z | (H z).rank<3} r := by
    simpa only [determinantLinearMatrix_eval] using rank k _ (determinantLinearMatrix_degree H)
  have e : complexity ({z | (H z).rank<2} : Set (Vec k n))ᶜ u := high k _ (by
    simpa only [determinantLinearMatrix_eval] using low k _ (determinantLinearMatrix_degree H))
  convert d.inter e using 1
  ext z
  change (H z).rank=2 ↔ (H z).rank<3 ∧ ¬(H z).rank<2
  omega

end DimensionGrowth
