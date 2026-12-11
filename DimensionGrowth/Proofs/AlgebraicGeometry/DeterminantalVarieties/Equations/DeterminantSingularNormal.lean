/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantProjectivePreservers
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantRulingFrames

/-! The full matrix model and the rank-two trace model descend over
the original finite field. Only a trace normal of rank three has no
complete row and column available for this reconstruction. -/

public noncomputable section
open Matrix Module
namespace DimensionGrowth

variable {k : Type} [Field k]

/-- A singular trace normal has a nonzero column and row factor
whose complete rulings are contained in its trace kernel. -/
theorem determinantField_singularNormalAxes (N : Mat k 3) (small : N.rank<3) :
    ∃ e d : Vec k 3,e≠0 ∧ d≠0 ∧ (∀ u : Vec k 3,(N*vecMulVec u d).trace=0) ∧
      ∀ v : Vec k 3,(N*vecMulVec e v).trace=0 := by
  have ker (A : Mat k 3) (low : A.rank<3) : ∃ v : Vec k 3,v≠0 ∧ A *ᵥ v=0 := by
    have dim := A.mulVecLin.finrank_range_add_finrank_ker
    rw [A.finrank_range_mulVecLin,finrank_fin_fun] at dim
    have nonzero : A.mulVecLin.ker≠⊥ := by intro z; rw [z,finrank_bot] at dim; omega
    obtain ⟨v,hv,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nonzero
    exact ⟨v,nz,hv⟩
  obtain ⟨e,ne,ke⟩ := ker N small
  obtain ⟨d,nd,kd⟩ := ker Nᵀ (N.rank_transpose ▸ small)
  refine ⟨e,d,ne,nd,fun u ↦ ?_,fun v ↦ ?_⟩
  · rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm,←dotProduct_transpose_mulVec,kd,dotProduct_zero]
  · rw [mul_vecMulVec,ke,zero_vecMulVec,trace_zero]

/-- Over any field, the projective factor actions on a trace section
are induced by invertible linear maps whenever the normal has rank
less than three. The two source and target normals may differ. -/
theorem determinantField_singularNormalPreservers (r : ℕ) (small : r<3) :
    determinantProjectiveIncidencePreservers k r := by
  intro n A B N P _ prk ia ib _ rb rk
  obtain ⟨R,left⟩ := B.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr ib)
  have inv (x : Vec k n) : R (B x)=x := DFunLike.congr_fun left x
  let T := A.comp R
  have lift (x : Vec k n) : T (B x)=A x := congrArg A (inv x)
  have faith (M : Mat k 3) (van : (P*M).trace=0) (z : T M=0) : M=0 := by
    obtain ⟨x,rfl⟩ := (show M∈Set.range B from rb.symm ▸ van)
    exact (congrArg B (ia (((lift x).symm.trans z).trans A.map_zero.symm))).trans B.map_zero
  have low (M : Mat k 3) (van : (P*M).trace=0) (cap : M.rank≤1) : (T M).rank≤1 := by
    obtain ⟨x,rfl⟩ := (show M∈Set.range B from rb.symm ▸ van)
    rw [lift]
    exact (rk x).mpr cap
  obtain ⟨e,d,ne,nd,rows,cols⟩ := determinantField_singularNormalAxes P (prk ▸ small)
  obtain ⟨twist,F,G,fi,gi,action⟩ := determinantField_twoAxisFrames P T e d ne nd rows cols faith low
  let U := F.toMatrix'
  let V := G.toMatrix'ᵀ
  have unit (J : Vec k 3 →ₗ[k] Vec k 3) (ji : Function.Injective J) : IsUnit J.toMatrix' :=
    Matrix.mulVec_injective_iff_isUnit.mp (show Function.Injective J.toMatrix'.mulVecLin by
      rw [LinearMap.mulVecLin_toMatrix']; exact ji)
  have uu : IsUnit U := unit F fi
  have uv : IsUnit V := (isUnit_transpose G.toMatrix').mpr (unit G gi)
  have eq (x : Vec k n) (cap : (B x).rank≤1) :
      ∃ c : k,(if twist then (A x)ᵀ else A x)=c • (U*B x*V) := by
    obtain ⟨_,u,v,_,mx⟩ := determinantRankOne_normalized (B x) cap
    have van : (P*B x).trace=0 := (show B x∈{M | (P*M).trace=0} from rb ▸ Set.mem_range_self x)
    obtain ⟨c,rep⟩ := action u v (mx ▸ van)
    have coords : U*vecMulVec u v*V=vecMulVec (F u) (G v) := by
      rw [mul_vecMulVec,vecMulVec_mul,show V=G.toMatrix'ᵀ from rfl,vecMul_transpose,
        G.toMatrix'_mulVec,show U=F.toMatrix' from rfl,F.toMatrix'_mulVec]
    exact ⟨c,by rw [←lift,mx,coords]; exact rep⟩
  cases twist with
  | false => exact ⟨false,U,V,uu,uv,eq⟩
  | true =>
    refine ⟨true,Vᵀ,Uᵀ,(isUnit_transpose V).mpr uv,(isUnit_transpose U).mpr uu,?_⟩
    intro x cap
    obtain ⟨c,rep⟩ := eq x cap
    exact ⟨c,by simpa only [Bool.true_eq,ite_true,transpose_transpose,transpose_smul,transpose_mul,Matrix.mul_assoc]
      using congrArg Matrix.transpose rep⟩

/-- A projective classification at normal rank three suffices for
all three residue-field models. -/
theorem formsOfDeterminant_of_invertibleNormal
    (classify : ∀ (k : Type) [Field k] [Fintype k],3<ringChar k →
      determinantProjectiveIncidencePreservers (Alg k) 3) : Claim.formsOfDeterminant := by
  apply formsOfDeterminant_of_projectiveFactors
  intro k _ _ char r allowed
  rcases allowed with rfl|rfl|rfl
  · exact determinantField_singularNormalPreservers 0 (by decide)
  · exact determinantField_singularNormalPreservers 2 (by decide)
  · exact classify k char

/-- The full determinant and its rank-two trace section over a finite
field of characteristic greater than three have an actual split or
Hermitian presentation with the asserted trace normal over that field. -/
theorem determinantField_singularNormalPresentation (k : Type) [Field k] [Fintype k]
    (large : 3<ringChar k) {n r : ℕ} (F : Poly k n) (full : effective F=n)
    (model : (r=0 ∧ determinantModel (geometric F)) ∨ (r=2 ∧ determinantSection (geometric F) r)) :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra k E),(finrank k E=1 ∨ finrank k E=2) ∧
      ∃ (L : Vec k n →ₗ[k] Mat E 3) (Λ : Mat E 3),Λ.rank=r ∧ matrixPresentation F L Λ := by
  have rank : r=0 ∨ r=2 := model.imp And.left And.left
  apply determinantField_presentationOfPreserver F full (model.imp id (fun h ↦ ⟨Or.inl h.1,h.2⟩))
  exact determinantField_preserverOfIncidence k large (rank.imp_right Or.inl)
    (determinantField_projectiveExtension (determinantField_singularNormalPreservers r (by omega)))

end DimensionGrowth
