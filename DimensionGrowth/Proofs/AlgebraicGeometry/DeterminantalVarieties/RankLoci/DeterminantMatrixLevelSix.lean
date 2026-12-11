/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantMatrixJoint
public import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantScalarProducts
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantOneSidedIncidence
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantOneSidedTrace
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents

/-! The full level-six incidence. At rank-one frequency the zero product
in either order leaves six displacement parameters. For the two scalar
products, the larger displacement ranks leave at most one frequency. -/

public noncomputable section
open Matrix Module
namespace DimensionGrowth

private theorem spaceFibre {k : Type} [Field k] [Infinite k] (W : Submodule k (Mat k 3)) {d : ℕ}
    (le : finrank k W≤d) : dimAtMost {v : Vec k 9 | ternaryMatrixFrame k v∈W} d := by
  let V := W.comap (ternaryMatrixFrame k).toLinearMap
  have same : finrank k V=finrank k W := by
    rw [show V=W.comap (ternaryMatrixFrame k).toLinearMap from rfl,
      Submodule.comap_equiv_eq_map_symm,LinearEquiv.finrank_map_eq]
  exact Or.inr ⟨_,subspace_affineDim V,by exact_mod_cast same.le.trans le⟩

private theorem oneSidedGeometry :
    ∃ b, ∀ (k : Type) [Field k] [IsAlgClosed k], ∃ S : Set (Vec k (9+9)),
      complexity S b ∧ dimAtMost S 11 ∧ ∀ (H A : Mat k 3), A.rank=1 →
        A*H=0 ∨ H*A=0 → determinantJointPoint H A∈S := by
  obtain ⟨r,rank⟩ := rankOneProduct_complexity (9+9)
  obtain ⟨b,image⟩ := determinantFrame_linearImage (9+9) (9+9) r
  refine ⟨b,?_⟩
  intro k _ _
  let K := ternaryMatrixFrame k
  let A := determinantJointShift k
  let H := determinantJointFrequency k
  let X := {z : Vec k (9+9) | (A z).rank=1 ∧ (A z*H z=0 ∨ H z*A z=0)}
  have cx : complexity X r := rank k A H
  have dx : dimAtMost X 11 := by
    apply incidence_dimension_over_tail (d:=5) (e:=6) X ⟨_,cx⟩ _ determinantMatrix_rankOneDimension
    · exact fun _ hz ↦ hz.1.le
    intro a
    by_cases one : (K a).rank=1
    · have left : finrank k (matrixLeftAnnihilator (K a))≤6 := by rw [matrixLeftAnnihilator_finrank,one]
      have right : finrank k (matrixRightAnnihilator (K a))≤6 := by
        rw [matrixRightAnnihilator,Submodule.comap_equiv_eq_map_symm,LinearEquiv.finrank_map_eq,
          matrixLeftAnnihilator_finrank,rank_transpose,one]
      apply dimAtMost_subset _ (dimAtMost_union (spaceFibre _ left) (spaceFibre _ right))
      intro h mem
      have hit := mem.2
      change A (Fin.append h a)*H (Fin.append h a)=0 ∨ H (Fin.append h a)*A (Fin.append h a)=0 at hit
      simp only [A,H,determinantJointShift_append,determinantJointFrequency_append] at hit
      exact hit.imp (mem_matrixLeftAnnihilator _ _).mpr (mem_matrixRightAnnihilator _ _).mpr
    · refine Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun h hz ↦ one ?_)
      simpa only [A,determinantJointShift_append] using hz.1
  let E := splitEndpointCoordinates k 9 9
  let J := E.symm.toLinearMap.comp ((LinearEquiv.prodComm k (Vec k 9) (Vec k 9)).toLinearMap.comp E.toLinearMap)
  have swap (h a : Mat k 3) : J (determinantJointPoint a h)=determinantJointPoint h a := by
    change Fin.append (back (determinantJointPoint a h)) (front (determinantJointPoint a h))=_
    rw [show back (determinantJointPoint a h)=K.symm a from funext fun i ↦ Fin.append_right ..,
      show front (determinantJointPoint a h)=K.symm h from funext fun i ↦ Fin.append_left ..]
    rfl
  have out := image k X J cx
  refine ⟨J '' X,out.1,out.2 11 dx,fun h a rk zero ↦ ⟨determinantJointPoint a h,?_,swap h a⟩⟩
  simpa only [X,A,H,Set.mem_ofPred_eq,determinantJointFrequency_point,determinantJointShift_point] using And.intro rk zero

theorem determinantMatrix_levelSixGeometry :
    ∃ b, ∀ (k : Type) [Field k] [IsAlgClosed k],
      ∃ S : Set (Vec k (9+9)), complexity S b ∧ dimAtMost S 11 ∧
        ∀ (H A : Mat k 3), H≠0 → detExceptional 6 H A → determinantJointPoint H A∈S := by
  obtain ⟨r,low⟩ := determinantFrame_rankLtComplexity (9+9) 2 1
  obtain ⟨v,nil⟩ := determinantFrame_rankLtComplexity (9+9) 1 1
  obtain ⟨o,nonzero⟩ := constructibleComplement_bound (9+9) v
  obtain ⟨e,high⟩ := constructibleComplement_bound (9+9) r
  obtain ⟨s,scalar⟩ := determinantScalarProducts_complexity (9+9)
  obtain ⟨b,zeroProduct⟩ := oneSidedGeometry
  let d := r+o+r*o
  let b₁ := d+(r+s)+d*(r+s)
  let b₂ := e+s+e*s
  refine ⟨b₁+b₂+b,?_⟩
  intro k _ _
  obtain ⟨W,cW,dW,inW⟩ := zeroProduct k
  let K := ternaryMatrixFrame k
  let H := determinantJointShift k
  let A := determinantJointFrequency k
  let P := {z : Vec k (9+9) | (H z).rank=1 ∧ ((A z).rank<2 ∨ A z∈determinantScalarProducts (H z))}
  let Q := {z : Vec k (9+9) | 2≤(H z).rank ∧ A z∈determinantScalarProducts (H z)}
  have rank (M : Vec k (9+9) →ₗ[k] Mat k 3) : complexity {z | (M z).rank<2} r := by
    simpa only [determinantLinearMatrix_eval] using low k _ (determinantLinearMatrix_degree M)
  have scalarBound := scalar k A H
  have positive : complexity ({z : Vec k (9+9) | (H z).rank<1} : Set _)ᶜ o := by
    apply nonzero
    simpa only [determinantLinearMatrix_eval] using nil k _ (determinantLinearMatrix_degree H)
  have cP : complexity P b₁ := by
    have both := ((rank H).inter positive).inter (complexity_union_add (rank A) scalarBound)
    convert both using 1
    ext z
    change ((H z).rank=1 ∧ _) ↔ ((H z).rank<2 ∧ ¬(H z).rank<1) ∧ _
    exact and_congr_left (fun _ ↦ by omega)
  have cQ : complexity Q b₂ := by
    convert (high k _ (rank H)).inter scalarBound using 1
    ext z
    change (2≤(H z).rank ∧ _) ↔ (¬(H z).rank<2 ∧ _)
    exact and_congr_left (fun _ ↦ by omega)
  have dP : dimAtMost P 10 := by
    apply incidence_dimension_over_tail (d:=5) (e:=5) P ⟨_,cP⟩ _ determinantMatrix_rankOneDimension
    · exact fun _ hz ↦ hz.1.le
    intro h
    by_cases one : (K h).rank=1
    · have cap : finrank k (determinantScalarProducts (K h))≤5 := by
        obtain ⟨sing,inv⟩ := determinantScalarProducts_finrank (K h)
        by_cases det : (K h).det=0
        · rw [sing det,one]; decide
        · exact (inv det).trans (by decide)
      apply dimAtMost_subset _ (dimAtMost_union determinantMatrix_rankOneDimension (spaceFibre _ cap))
      intro a mem
      have pt := mem.2
      change (A (Fin.append a h)).rank<2 ∨ A (Fin.append a h)∈determinantScalarProducts (H (Fin.append a h)) at pt
      simp only [A,H,determinantJointFrequency_append,determinantJointShift_append] at pt
      exact pt.imp Nat.le_of_lt_succ id
    · refine Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun a mem ↦ one ?_)
      simpa only [H,determinantJointShift_append] using mem.1
  have dQ : dimAtMost Q 10 := by
    apply incidence_dimension_over_tail (d:=9) (e:=1) Q ⟨_,cQ⟩ Set.univ
      (dimAtMost_of_affineDim_le _ (affineDim_univ 9).le) (fun _ _ ↦ Set.mem_univ _)
    intro h
    by_cases rk : 2≤(K h).rank
    · have cap : finrank k (determinantScalarProducts (K h))≤1 := by
        obtain ⟨sing,inv⟩ := determinantScalarProducts_finrank (K h)
        by_cases det : (K h).det=0
        · rw [sing det]; exact Nat.pow_le_pow_left (by omega : 3-(K h).rank≤1) 2
        · exact inv det
      apply dimAtMost_subset _ (spaceFibre _ cap)
      intro a mem
      exact (by simpa only [H,A,determinantJointFrequency_append,determinantJointShift_append] using mem.2 :
        K a∈determinantScalarProducts (K h))
    · refine Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun a mem ↦ rk ?_)
      simpa only [H,determinantJointShift_append] using mem.1
  refine ⟨P∪Q∪W,complexity_union_add (complexity_union_add cP cQ) cW,
    dimAtMost_union (determinantJoint_dimension_mono (d:=10) (dimAtMost_union dP dQ) (by decide)) dW,?_⟩
  intro h a nz level
  have positive : 1≤h.rank := by
    by_contra! small
    exact nz ((determinantFrame_rankLtOne _).mp small)
  have hit (mem : a∈determinantScalarProducts h) : determinantJointPoint h a∈P∪Q := by
    simp only [P,Q,H,A,Set.mem_union,Set.mem_ofPred_eq,determinantJointShift_point,determinantJointFrequency_point]
    by_cases rk : h.rank=1
    · exact Or.inl ⟨rk,Or.inr mem⟩
    · exact Or.inr ⟨by omega,mem⟩
  rcases level with zero|⟨one,rh|left|right⟩|⟨inv,sp⟩|⟨_,left,right⟩
  · exact Or.inl (hit (zero ▸ Submodule.zero_mem _))
  · apply Or.inl (Or.inl ?_)
    simp only [P,H,A,Set.mem_ofPred_eq,determinantJointShift_point,determinantJointFrequency_point]
    exact ⟨rh,Or.inl (by omega)⟩
  · exact Or.inr (inW h a one (Or.inl left))
  · exact Or.inr (inW h a one (Or.inr right))
  · exact Or.inl (hit (determinantScalarProducts_of_invertible a h inv sp))
  · apply Or.inl (hit ?_)
    change a*h∈k ∙ (1 : Mat k 3) ∧ h*a∈k ∙ (1 : Mat k 3)
    rw [left,right]
    exact ⟨Submodule.zero_mem _,Submodule.zero_mem _⟩

end DimensionGrowth
