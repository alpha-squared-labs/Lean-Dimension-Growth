/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.PlaneSections.TopTwistHyperplaneCutDimension
import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarProjection
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointDiagonal
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations

/-! Exact averaging over every affine hyperplane normal and offset in the
original residue field. The normal zero is included. -/
@[expose] public noncomputable section
open MvPolynomial Module
open scoped Classical
namespace DimensionGrowth

def topTwistMaskedSum {k : Type} [Field k] [Fintype k] {n : ℕ}
    (S : Set (Vec (Alg k) n)) (P : Poly k n) (ψ : AddChar k ℂ) : ℂ :=
  phaseSum ψ {x | geomGrid S x} (fun x ↦ eval x P)

private theorem cut_grid {k : Type} [Field k] {n : ℕ} (S : Set (Vec (Alg k) n))
    (v : Vec k (n+1)) (x : Vec k n) :
    geomGrid (topTwistHyperplaneCut S (extendVec (algebraMap k (Alg k)) v)) x ↔
    geomGrid S x ∧ dot (front v) x=v (Fin.last n) := by
  let ι := algebraMap k (Alg k)
  have read : dot (front (extendVec ι v)) (extendVec ι x)=ι (dot (front v) x) := by
    simp only [dot,map_sum,map_mul,front,extendVec]
  change (_ ∧ dot (front (extendVec ι v)) (extendVec ι x)=ι (v (Fin.last n))) ↔ _
  rw [read,ι.injective.eq_iff];rfl

theorem topTwist_hyperplaneAverage {k : Type} [Field k] [Fintype k] {n : ℕ}
    (S : Set (Vec (Alg k) n)) (P : Poly k n) (ψ : AddChar k ℂ) :
    (Fintype.card k:ℂ)^n * topTwistMaskedSum S P ψ =
      ∑ v : Vec k (n+1),topTwistMaskedSum (topTwistHyperplaneCut S (extendVec (algebraMap k (Alg k)) v)) P ψ := by
  let term (x : Vec k n) := ψ (eval x P)
  let scale (v : Vec k (n+1)) := topTwistMaskedSum (topTwistHyperplaneCut S (extendVec (algebraMap k (Alg k)) v)) P ψ
  have each (a : Vec k n) : (∑ t : Vec k 1, scale (Fin.append a t))=topTwistMaskedSum S P ψ := by
    simp only [scale,topTwistMaskedSum,phaseSum,Set.mem_ofPred_eq,cut_grid]
    change (∑ t : Vec k 1,∑ x : Vec k n, if geomGrid S x ∧ dot (front (Fin.append a t)) x=Fin.append a t (Fin.last n)
      then term x else 0)=_
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    have read (t : Vec k 1) : front (Fin.append a t)=a := funext (Fin.append_left a t)
    have last (t : Vec k 1) : Fin.append a t (Fin.last n)=t 0 := Fin.append_right a t 0
    simp only [read,last]
    by_cases hx : geomGrid S x
    · simp only [hx,true_and,ite_true]
      let t₀ : Vec k 1 := fun _ ↦ dot a x
      have eq (t : Vec k 1) : dot a x=t 0 ↔ t=t₀ := by
        refine ⟨fun h ↦ funext fun j ↦ ?_,fun h ↦ (congrFun h 0).symm⟩
        simpa only [Subsingleton.elim j 0] using h.symm
      simp [eq,term]
    · simp [hx]
  change _=∑ v,scale v
  rw [←(Fin.appendEquiv (α:=k) n 1).sum_comp,Fintype.sum_prod_type]
  change _=∑ a : Vec k n,∑ t : Vec k 1, scale (Fin.append a t)
  simp [each,Vec]

/-- Cardinality-weighted summation of a pointwise three-term estimate. -/
theorem topTwist_sumTwoExceptions {ι : Type} [Fintype ι] (S T : Set ι) (f : ι → ℂ)
    (A B C : ℝ) (point : ∀ i, ‖f i‖≤(if i∈S then A else 0)+(if i∈T then B else 0)+C) :
    ‖∑ i,f i‖≤(S.ncard:ℝ)*A+(T.ncard:ℝ)*B+(Fintype.card ι:ℝ)*C := by
  apply (norm_sum_le ..).trans
  apply (Finset.sum_le_sum (fun i _ ↦ point i)).trans_eq
  have count (U : Set ι) (a : ℝ) : (∑ i : ι,if i∈U then a else 0)=(U.ncard:ℝ)*a := by
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    have u : ((Finset.univ : Finset ι).filter (·∈U):Set ι)=U := by ext;simp
    exact congrArg (fun s : ℕ ↦ (s:ℝ)*a) ((Set.ncard_coe_finset _).symm.trans (congrArg Set.ncard u))
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,count,count,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

/-- Cutting a constructible mask by a single hyperplane preserves uniform
complexity. -/
theorem topTwist_cutComplexity {K : Type} [Field K] {n b : ℕ} (S : Set (Vec K n))
    (size : complexity S b) (v : Vec K (n+1)) :
    complexity (topTwistHyperplaneCut S v) (b+(n+1+1)+b*(n+1+1)) := by
  let F := linForm (front v)-MvPolynomial.C (v (Fin.last n))
  let C : Chart K n := ⟨[F],[]⟩
  have hC : C.bounded 1 := by
    refine ⟨by simp [C],?_⟩
    intro g hg
    obtain rfl : g=F := by simpa [C] using hg
    have lin : (linForm (front v)).IsHomogeneous 1 := IsHomogeneous.sum _ _ 1 fun i _ ↦ isHomogeneous_C_mul_X _ _
    exact (totalDegree_sub ..).trans (max_le lin.totalDegree_le (by simp))
  convert size.inter (Chart.complexity_carrier hC) using 1
  ext x
  change (x∈S ∧ dot (front v) x=v (Fin.last n)) ↔ x∈S ∧ (∀ Q∈[F],eval x Q=0) ∧
    (∀ Q∈([] : List (Poly K n)),eval x Q≠0)
  simp [F,linForm,dot,sub_eq_zero]

end DimensionGrowth
