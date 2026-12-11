/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantRankOnePencils
import Mathlib.LinearAlgebra.Center
import Mathlib.Data.Matrix.Basis

/-! The rank-one points span the trace section, and every linear space
of rank-one matrices is contained in a single column or row ruling. -/

public noncomputable section
open Matrix Module
namespace DimensionGrowth

variable {k : Type} [Field k]

/-- If one linear map is pointwise proportional to a second, it is
globally proportional. The assertion includes points of the kernel. -/
private theorem linearMap_proportional {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (A B : V →ₗ[k] W)
    (localScalar : ∀ x, ∃ c : k, B x=c • A x) : ∃ c : k, B=c • A := by
  obtain ⟨J,sectionJ⟩ := A.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr A.surjective_rangeRestrict)
  have lift (u : A.range) : A (J u)=(u:W) :=
    congrArg Subtype.val (DFunLike.congr_fun sectionJ u)
  let L := B.codRestrict A.range fun x ↦ by
    obtain ⟨c,hc⟩ := localScalar x
    exact hc ▸ A.range.smul_mem c (A.mem_range_self x)
  let T := L.comp J
  obtain ⟨c,multiple⟩ := T.exists_eq_smul_id_of_forall_notLinearIndependent (fun u ind ↦ by
    obtain ⟨d,hd⟩ := localScalar (J u)
    have eq : d • u=T u := Subtype.ext (by change d • (u:W)=B (J u); rw [hd,lift])
    exact (LinearIndependent.pair_iff' (ind.ne_zero 0)).mp ind d eq)
  refine ⟨c,LinearMap.ext fun x ↦ ?_⟩
  let u := A.rangeRestrict x
  obtain ⟨d,hd⟩ := localScalar (x-J u)
  have zero : A x-A (J u)=0 := sub_eq_zero.mpr (lift u).symm
  rw [B.map_sub,A.map_sub,zero,smul_zero,sub_eq_zero] at hd
  have scalar : T u=c • u := by rw [multiple]; rfl
  exact hd.trans (congrArg Subtype.val scalar)

/-- The rank-one incidence section spans the complete trace hyperplane.
The statement holds over the ground field, for arbitrary trace normal. -/
theorem determinantField_rankOneSpan (N : Mat k 3) :
    (Submodule.span k {M : Mat k 3 | M.rank≤1 ∧ (N*M).trace=0} : Set (Mat k 3)) =
      {M | (N*M).trace=0} := by
  let H : Dual k (Mat k 3) := (traceLinearMap (Fin 3) k k).comp (LinearMap.mulLeft k N)
  let S := Submodule.span k {M : Mat k 3 | M.rank≤1 ∧ (N*M).trace=0}
  have inside : S≤H.ker := Submodule.span_le.mpr (fun _ h ↦ h.2)
  ext M
  constructor
  · exact fun h ↦ inside h
  · intro on
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff S M).mp
    intro φ orth
    let tensor := vecMulVecBilin k k (m:=Fin 3) (n:=Fin 3) (A:=k)
    let A := tensor.compr₂ H
    let B := tensor.compr₂ φ
    have prop (x : Vec k 3) : ∃ c : k,B x=c • A x := by
      have ker : (A x).ker≤(B x).ker := fun y hy ↦ (Submodule.mem_dualAnnihilator φ).mp orth (vecMulVec x y)
        (Submodule.subset_span ⟨rank_vecMulVec_le x y,hy⟩)
      have proportional : B x∈k ∙ A x := by
        simpa using mem_span_of_iInf_ker_le_ker (L:=fun _ : Unit ↦ A x) (by simpa using ker)
      obtain ⟨c,eq⟩ := Submodule.mem_span_singleton.mp proportional
      exact ⟨c,eq.symm⟩
    obtain ⟨c,scalar⟩ := linearMap_proportional A B prop
    have basis (i j : Fin 3) (a : k) : φ (Matrix.single i j a)=c*H (Matrix.single i j a) := by
      have atOne : φ (Matrix.single i j (1:k))=c*H (Matrix.single i j (1:k)) := by
        simp only [Matrix.single_eq_single_vecMulVec_single]
        exact DFunLike.congr_fun (DFunLike.congr_fun scalar (Pi.single i 1)) (Pi.single j 1)
      have atScale : Matrix.single i j a = a • Matrix.single i j (1:k) := by simp [Matrix.smul_single]
      rw [atScale,φ.map_smul,H.map_smul,smul_eq_mul,smul_eq_mul,atOne]
      ring
    have compare (X : Mat k 3) : φ X=c*H X := by
      nth_rw 1 [X.matrix_eq_sum_single]
      simp only [map_sum,basis,←Finset.mul_sum]
      exact congrArg (c*·) (by simpa only [map_sum] using (congrArg H X.matrix_eq_sum_single).symm)
    exact (compare M).trans (by rw [show H M=0 from on,mul_zero])

/-- An entire linear subspace of the rank-one cone has a common
column line or a common row line. This works over any field. -/
theorem determinantField_rankOneRuling (S : Submodule k (Mat k 3))
    (low : ∀ M∈S,M.rank≤1) : (∃ u : Vec k 3, u≠0 ∧ ∀ M∈S, ∃ y, M=vecMulVec u y) ∨
      (∃ v : Vec k 3,v≠0 ∧ ∀ M∈S,∃ x,M=vecMulVec x v) := by
  by_cases trivial : S=⊥
  · refine Or.inl ⟨Pi.single 0 1,fun z ↦ (one_ne_zero : (1:k)≠0) (by simpa using congrFun z 0),?_⟩
    intro M mem
    exact ⟨0,((Submodule.mem_bot k).mp (trivial ▸ mem)).trans (vecMulVec_zero _).symm⟩
  obtain ⟨D,mem,nonzero⟩ := Submodule.exists_mem_ne_zero_of_ne_bot trivial
  obtain ⟨_,u,v,_,eq⟩ := determinantRankOne_normalized D (low D mem)
  have nu : u≠0 := by intro h; rw [eq,h,zero_vecMulVec] at nonzero; contradiction
  have nv : v≠0 := by intro h; rw [eq,h,vecMulVec_zero] at nonzero; contradiction
  let U : Submodule k (Mat k 3) := (vecMulVecBilin k k u (n:=Fin 3)).range
  let V : Submodule k (Mat k 3) := ((vecMulVecBilin k k (m:=Fin 3) (n:=Fin 3) (A:=k)).flip v).range
  have covered : (S:Set (Mat k 3))⊆(U:Set (Mat k 3))∪(V:Set (Mat k 3)) := by
    intro M hM
    rcases determinantRankOne_pencil M u v nu nv (low M hM) (eq ▸ low (M+D) (S.add_mem hM mem)) with
      ⟨y,rep⟩|⟨x,rep⟩
    · exact Or.inl ⟨y,rep.symm⟩
    · exact Or.inr ⟨x,rep.symm⟩
  rcases AddSubgroupClass.subset_union.mp covered with left|right
  · exact Or.inl ⟨u,nu,fun M hM ↦ (left hM).imp (fun _ rep ↦ rep.symm)⟩
  · exact Or.inr ⟨v,nv,fun M hM ↦ (right hM).imp (fun _ rep ↦ rep.symm)⟩

/-- Two column rulings share a nonzero row factor on the trace section. -/
theorem determinantField_commonRow (N : Mat k 3) (u w : Vec k 3) :
    ∃ y : Vec k 3, y≠0 ∧ (N*vecMulVec u y).trace=0 ∧ (N*vecMulVec w y).trace=0 := by
  let H := (traceLinearMap (Fin 3) k k).comp (LinearMap.mulLeft k N)
  let D := (vecMulVecBilin k k (m:=Fin 3) (n:=Fin 3) (A:=k)).compr₂ H
  let L : Vec k 3 →ₗ[k] Vec k 2 := LinearMap.pi ![D u,D w]
  have cap := L.range.finrank_le.trans_eq (finrank_fin_fun k)
  have total := L.finrank_range_add_finrank_ker
  rw [finrank_fin_fun] at total
  have nonzero : L.ker≠⊥ := fun eq ↦ by rw [eq,finrank_bot] at total; omega
  obtain ⟨y,hy,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nonzero
  exact ⟨y,nz,congrFun (show L y=0 from hy) 0,congrFun (show L y=0 from hy) 1⟩

/-- Projective agreement on all rank-one points of the trace section
gives one scalar on its entire linear span. Scalar uniqueness on each
ruling and a common incident row join any two nonzero column factors. -/
theorem determinantField_scalarOnIncidence {W : Type} [AddCommGroup W] [Module k W]
    (N : Mat k 3) (A B : Mat k 3 →ₗ[k] W)
    (faithful : ∀ M : Mat k 3,(N*M).trace=0 → B M=0 → M=0)
    (projective : ∀ M : Mat k 3,M.rank≤1 → (N*M).trace=0 → ∃ c : k,A M=c • B M) :
    ∃ c : k,∀ M : Mat k 3,(N*M).trace=0 → A M=c • B M := by
  let H := (traceLinearMap (Fin 3) k k).comp (LinearMap.mulLeft k N)
  let tensor := vecMulVecBilin k k (m:=Fin 3) (n:=Fin 3) (A:=k)
  have fibre (J : Vec k 3 →ₗ[k] Mat k 3) (low : ∀ x,(J x).rank≤1) :
      ∃ c : k,∀ x, (N*J x).trace=0 → A (J x)=c • B (J x) := by
    let D := (H.comp J).ker
    let G := J.comp D.subtype
    obtain ⟨c,eq⟩ := linearMap_proportional (B.comp G) (A.comp G)
      (fun x ↦ projective _ (low x) x.property)
    exact ⟨c,fun x hx ↦ DFunLike.congr_fun eq (⟨x,hx⟩ : D)⟩
  choose col colVal using fun u : Vec k 3 ↦ fibre (tensor u) (fun y ↦ rank_vecMulVec_le u y)
  choose row rowVal using fun y : Vec k 3 ↦ fibre (tensor.flip y) (fun u ↦ rank_vecMulVec_le u y)
  let e : Vec k 3 := Pi.single 0 1
  have ne : e≠0 := fun zero ↦ (one_ne_zero : (1:k)≠0) (by simpa [e] using congrFun zero 0)
  have meet (u y : Vec k 3) (nu : u≠0) (ny : y≠0) (zero : (N*vecMulVec u y).trace=0) :
      col u=row y := by
    have nz : B (vecMulVec u y)≠0 := by
      intro van
      obtain ⟨i,hi⟩ := Function.ne_iff.mp nu
      obtain ⟨j,hj⟩ := Function.ne_iff.mp ny
      exact mul_ne_zero hi hj (congrFun (congrFun (faithful _ zero van) i) j)
    exact smul_left_injective k nz ((colVal u y zero).symm.trans (rowVal y u zero))
  have same (u : Vec k 3) (nu : u≠0) : col u=col e := by
    obtain ⟨y,ny,one,two⟩ := determinantField_commonRow N u e
    exact (meet u y nu ny one).trans (meet e y ne ny two).symm
  let D := (A-col e • B).ker
  have contained : Submodule.span k {M : Mat k 3 | M.rank≤1 ∧ (N*M).trace=0} ≤ D := by
    apply Submodule.span_le.mpr
    rintro M ⟨rk,zero⟩
    obtain ⟨i,u,y,one,rfl⟩ := determinantRankOne_normalized M rk
    have nu : u≠0 := by rintro rfl; simp at one
    have rep := colVal u y zero
    rw [same u nu] at rep
    exact sub_eq_zero.mpr rep
  refine ⟨col e,fun M zero ↦ sub_eq_zero.mp (contained ?_)⟩
  change M∈(Submodule.span k {M : Mat k 3 | M.rank≤1 ∧ (N*M).trace=0} : Set (Mat k 3))
  rw [determinantField_rankOneSpan]
  exact zero

end DimensionGrowth
