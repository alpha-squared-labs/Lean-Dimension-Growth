/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantMatrixJoint
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantRankTwoFinite
public import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantNoncyclicFinite
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus

/-! The level-five locus of a full determinant. A rank-one matrix has
five parameters. For invertible displacement and noncyclic product, or
for rank-two displacement and either compression test, a fixed
displacement leaves at most six frequency parameters. -/

public noncomputable section
open Matrix Module
namespace DimensionGrowth

private def rankTwoLocus (k : Type) [Field k] (s : Bool) : Set (Vec k (9+9)) :=
  {z | (determinantJointShift k z).rank=2 ∧
    determinantRankTwoTest s (determinantJointShift k z) (determinantJointFrequency k z)}

private theorem rankTwoDimension {k : Type} [Field k] [IsAlgClosed k] (s : Bool)
    (cx : ∃ b, complexity (rankTwoLocus k s) b) : dimAtMost (rankTwoLocus k s) 15 := by
  apply incidence_dimension_over_tail (d:=9) (e:=6) _ cx Set.univ
    (dimAtMost_of_affineDim_le _ (affineDim_univ 9).le) (fun _ _ ↦ Set.mem_univ _)
  intro h
  let H := ternaryMatrixFrame k h
  by_cases rk : H.rank=2
  · have bound : dimAtMost {a : Vec k 9 | determinantRankTwoTest s H (ternaryMatrixFrame k a)} 6 := by
      cases s
      · exact determinantRankTwo_lowFibre H rk
      · exact determinantRankTwo_scalarFibre_dimension H rk
    apply dimAtMost_subset _ bound
    intro a ha
    exact (by simpa only [determinantJointShift_append,determinantJointFrequency_append] using ha.2 :
      determinantRankTwoTest s H (ternaryMatrixFrame k a))
  · refine Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun a ha ↦ rk ?_)
    simpa only [determinantJointShift_append] using ha.1

theorem determinantMatrix_levelFiveGeometry :
    ∃ b, ∀ (k : Type) [Field k] [IsAlgClosed k],
    ∃ S : Set (Vec k (9+9)), complexity S b ∧ dimAtMost S 15 ∧
      ∀ (H A : Mat k 3), detExceptional 5 H A → determinantJointPoint H A∈S := by
  obtain ⟨r,rank⟩ := determinantFrame_rankLtComplexity (9+9) 2 1
  obtain ⟨d,cyclic⟩ := determinantNoncyclic_productComplexity (9+9)
  obtain ⟨c,two⟩ := determinantRankTwo_rankComplexity (9+9)
  obtain ⟨t,tests⟩ := determinantRankTwoTest_complexity (9+9) true
  obtain ⟨u,testl⟩ := determinantRankTwoTest_complexity (9+9) false
  let b := (9+9)+3+1
  refine ⟨r+r+(b+d+b*d)+(c+t+c*t)+(c+u+c*u),?_⟩
  intro k _ _
  let K := ternaryMatrixFrame k
  let A := determinantJointFrequency k
  let H := determinantJointShift k
  let P := {z : Vec k (9+9) | (A z).rank<2}
  let Q := {z : Vec k (9+9) | (H z).rank<2}
  let R := {z : Vec k (9+9) | (H z).det≠0 ∧
    ¬LinearIndependent k (![1,A z*H z,(A z*H z)^2] : Fin 3 → Mat k 3)}
  let T (s : Bool) := {z : Vec k (9+9) | (H z).rank=2 ∧ determinantRankTwoTest s (H z) (A z)}
  have low (M : Vec k (9+9) →ₗ[k] Mat k 3) : complexity {z | (M z).rank<2} r := by
    simpa only [determinantLinearMatrix_eval] using rank k _ (determinantLinearMatrix_degree M)
  have cR : complexity R (b+d+b*d) := (determinantFrame_invertibleComplexity (9+9) k H).inter
    (by simpa only [add_zero] using cyclic k A H 0)
  have cT : complexity (T true) (c+t+c*t) := (two k H).inter (by simpa only [add_zero] using tests k H A 0)
  have cU : complexity (T false) (c+u+c*u) := (two k H).inter (by simpa only [add_zero] using testl k H A 0)
  have branch : dimAtMost {a : Vec k 9 | (K a).rank≤1} 6 :=
    determinantJoint_dimension_mono (d:=5) determinantMatrix_rankOneDimension (by decide)
  have whole : dimAtMost (Set.univ : Set (Vec k 9)) 9 := dimAtMost_of_affineDim_le _ (affineDim_univ 9).le
  have dP : dimAtMost P 15 := by
    apply incidence_dimension_over_tail (d:=9) (e:=6) P ⟨_,low A⟩ Set.univ whole (fun _ _ ↦ Set.mem_univ _)
    intro h
    apply dimAtMost_subset _ branch
    intro a ha
    exact Nat.le_of_lt_succ (by simpa only [P,A,Set.mem_ofPred_eq,determinantJointFrequency_append] using ha)
  have dQ : dimAtMost Q 15 := by
    apply incidence_dimension_over_tail (d:=6) (e:=9) Q ⟨_,low H⟩ _ branch (fun _ hz ↦ Nat.le_of_lt_succ hz)
    exact fun _ ↦ dimAtMost_subset (Set.subset_univ _) whole
  have dR : dimAtMost R 15 := by
    apply incidence_dimension_over_tail (d:=9) (e:=6) R ⟨_,cR⟩ Set.univ whole (fun _ _ ↦ Set.mem_univ _)
    intro h
    apply dimAtMost_subset _ (determinantNoncyclic_image_dimension (K.symm.toLinearMap.comp (LinearMap.mulRight k (K h)⁻¹)))
    intro a mem
    have facts : (K h).det≠0 ∧ ¬LinearIndependent k (![1,K a*K h,(K a*K h)^2] : Fin 3 → Mat k 3) := by
      simpa only [R,H,A,Set.mem_ofPred_eq,determinantJointShift_append,determinantJointFrequency_append] using mem
    refine ⟨K a*K h,facts.2,?_⟩
    change K.symm (K a*K h*(K h)⁻¹)=a
    rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr facts.1),mul_one,K.symm_apply_apply]
  let S := P∪Q∪R∪T true∪T false
  refine ⟨S,complexity_union_add (complexity_union_add (complexity_union_add
    (complexity_union_add (low A) (low H)) cR) cT) cU,
    dimAtMost_union (dimAtMost_union (dimAtMost_union (dimAtMost_union dP dQ) dR)
      (rankTwoDimension true (cx:=⟨_,cT⟩))) (rankTwoDimension false (cx:=⟨_,cU⟩)),?_⟩
  intro h a level
  simp only [S,P,Q,R,T,A,H,Set.mem_union,Set.mem_ofPred_eq,determinantJointFrequency_point,determinantJointShift_point]
  rcases level with low|noncyclic|⟨two,scalar|nil⟩|⟨one,_⟩
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Nat.lt_succ_of_le low))))
  · exact Or.inl (Or.inl (Or.inr noncyclic))
  · exact Or.inl (Or.inr ⟨two,scalar⟩)
  · exact Or.inr ⟨two,nil⟩
  · exact Or.inl (Or.inl (Or.inl (Or.inr (by omega))))

end DimensionGrowth
