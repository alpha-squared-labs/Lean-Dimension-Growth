/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.RankStrata.RankFourHessianCentres
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpacePolarTensor
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres
import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinarySectionDiscriminant
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-! The polar test when the nondegenerate binary output is nonzero on
the transverse radical. The test uses the original cubic and the same
hyperplane for every normal direction. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k] {n : ℕ}

/-- A symmetric restriction of rank at least three supplies three
vectors of the original space with nonsingular Gram matrix. -/
private theorem restrictedGramTriple (Q : Mat k n) (sym : Q.IsSymm)
    (S : Submodule k (Vec k n)) (rank : finrank k (restrictedMatrixRadical Q S) + 3 ≤ finrank k S) :
    ∃ u : Fin 3 → S, (Matrix.of fun i j ↦ (u i).val ⬝ᵥ Q *ᵥ (u j).val).det ≠ 0 := by
  classical
  let B := (Matrix.toBilin' Q).restrict S
  have eq (x y : S) : B x y = x.val ⬝ᵥ Q *ᵥ y.val := Matrix.toBilin'_apply' Q _ _
  have symmetric : LinearMap.IsSymm B := ⟨fun x y ↦ by
    simp only [eq,RingHom.id_apply]; exact sym.dotProduct_mulVec_comm⟩
  let := invertibleOfNonzero (show (2:k) ≠ 0 by norm_num)
  obtain ⟨b,ortho⟩ := LinearMap.BilinForm.exists_orthogonal_basis symmetric
  let M : Matrix (Fin n) (Fin (finrank k S)) k := Matrix.of fun i j ↦ (b j).val i
  have cols : M.col = S.subtype ∘ b := rfl
  have injective : Function.Injective M.mulVecLin := Matrix.mulVec_injective_iff.mpr
    (cols ▸ b.linearIndependent.map' S.subtype S.ker_subtype)
  have range : M.mulVecLin.range = S := by
    rw [M.range_mulVecLin,cols,Set.range_comp,← Submodule.map_span,b.span_eq,Submodule.map_top,S.range_subtype]
  let w := fun i ↦ B (b i) (b i)
  have diag : Mᵀ * Q * M = Matrix.diagonal w := by
    ext i j
    rw [Matrix.mul_assoc]
    change (b i).val ⬝ᵥ Q *ᵥ (b j).val = _
    rw [← eq, Matrix.diagonal_apply]
    split_ifs with h
    · subst j; rfl
    · exact ortho h
  have count := flagFrame_gramRank M Q injective
  rw [range,diag,Matrix.rank_diagonal] at count
  have enough : 3 ≤ Fintype.card {i // w i ≠ 0} :=
    Nat.le_of_add_le_add_left (rank.trans_eq count.symm)
  let e := (Fin.castLEEmb enough).trans (Fintype.equivFin {i // w i ≠ 0}).symm.toEmbedding
  let u := fun i ↦ b (e i).val
  refine ⟨u,?_⟩
  have small : (Matrix.of fun i j ↦ (u i).val ⬝ᵥ Q *ᵥ (u j).val) =
      Matrix.diagonal (fun i ↦ w (e i).val) := by
    ext i j
    rw [Matrix.of_apply,← eq, Matrix.diagonal_apply]
    split_ifs with h
    · subst j; rfl
    · exact ortho (fun h' ↦ h (e.injective (Subtype.ext h')))
  rw [small,Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (e i).property

/-- For a nonsingular single output and a transverse form of rank at
least three, failure of the full polar test puts the radical in the
kernel of the output. -/
theorem binaryOutput_radical_le_of_failedTest {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A E S H : Submodule k (Vec k n)} {R : ℕ} (flag : normalFlag F A S H R)
    (binary : oneBinaryOutput F E S H) (rank : 3 ≤ R) (failed : ¬polarTest F A S H) : A ≤ E := by
  classical
  by_contra missed
  obtain ⟨a,ha,notE⟩ := Set.not_subset.mp missed
  obtain ⟨aS,sH,_,y,Q,ny,sym,hyper,grad,rad,dim⟩ := flag
  obtain ⟨eS,_,_,L,φ,N,sur,nonzero,ns,det,kerL,kerφ,output⟩ := binary
  let a' : S := ⟨a,aS ha⟩
  have active : φ a' ≠ 0 := fun z ↦ notE ((kerφ a').mp z)
  have inRad : A = restrictedMatrixRadical Q S := SetLike.coe_injective
    (rad.trans (Set.ext fun x ↦ (mem_restrictedMatrixRadical Q S x).symm))
  obtain ⟨u,gram⟩ := restrictedGramTriple Q sym S (by rw [← inRad]; omega)
  let t (i : Fin 3) : Vec k n := (u i).val - (φ (u i) / φ a') • a
  have onE (i) : t i ∈ E := by
    let s : S := u i - (φ (u i) / φ a') • a'
    apply (kerφ s).mp
    simp [s,div_mul_cancel₀ _ active]
  have annihilate (x : Vec k n) (hx : x ∈ S) : x ⬝ᵥ Q *ᵥ a = 0 :=
    ((mem_restrictedMatrixRadical Q S a).mp (inRad ▸ ha)).2 x hx
  have same (i j) : t i ⬝ᵥ Q *ᵥ t j = (u i).val ⬝ᵥ Q *ᵥ (u j).val := by
    have left (x : Vec k n) (hx : x ∈ S) : a ⬝ᵥ Q *ᵥ x = 0 :=
      sym.dotProduct_mulVec_comm.trans (annihilate x hx)
    simp [t,mulVec_sub,mulVec_smul,sub_dotProduct,dotProduct_sub,annihilate _ (u i).property,
      left _ (u j).property,annihilate _ (aS ha)]
  obtain ⟨j,hj⟩ : ∃ j, y j ≠ 0 := by contrapose! ny; exact funext ny
  let z : Vec k n := Pi.single j 1
  have nz : z ⬝ᵥ y ≠ 0 := by simpa [z] using hj
  have outside : z ∉ H := fun hz ↦ nz ((dotProduct_comm _ _).trans ((Set.ext_iff.mp hyper z).mp hz))
  have triple (i j) : cubicMixedPolar F z (t i) (t j) =
      (2*(z ⬝ᵥ y))*((u i).val ⬝ᵥ Q *ᵥ (u j).val) := by
    rw [cubicMixedPolar_matrix]
    change t i ⬝ᵥ cubicHessianMap F z *ᵥ t j = _
    rw [cubicHessianMap_apply hom,cubicHessian_triple_swap hom,
      normalGradient_hessianPair hom sym grad (eS (onE i)) (eS (onE j)),dotProduct_smul,smul_eq_mul,same]
    ring
  apply failed
  intro v hv off
  let v' : H := ⟨v,hv⟩
  have nv : L v' ≠ 0 := fun h ↦ off ((kerL v').mp h)
  have nrow : N *ᵥ L v' ≠ 0 := fun h ↦ nv (Matrix.mulVec_injective_of_det_ne_zero det
    (h.trans (N.mulVec_zero).symm))
  obtain ⟨j,nj⟩ : ∃ j, (N *ᵥ L v') j ≠ 0 := by contrapose! nrow; exact funext nrow
  obtain ⟨w,hw⟩ := sur (Pi.single j 1)
  have pair : L w ⬝ᵥ N *ᵥ L v' ≠ 0 := by simpa [hw] using nj
  have plane : (E : Set _) = {x | x ∈ S ∧ eval x (polar (polar F v) w.val) = 0} := by
    ext x
    by_cases hx : x ∈ S
    · let s : S := ⟨x,hx⟩
      change x ∈ E ↔ x ∈ S ∧ _
      rw [and_iff_right hx,← hessian_doublePolar,← (kerφ s),binaryOutput_polarPair hom L φ N ns output s w v']
      simp only [mul_eq_zero,NeZero.ne (2:k),pair,false_or,or_false]
    · exact iff_of_false (fun h ↦ hx (eS h)) (fun h ↦ hx h.1)
  have codim : finrank k E + 1 = finrank k S := by
    have kernel : φ.ker.map S.subtype = E := by
      ext x
      exact ⟨fun ⟨s,hs,eq⟩ ↦ eq ▸ (kerφ s).mp hs,fun h ↦ ⟨⟨x,eS h⟩,(kerφ _).mpr h,rfl⟩⟩
    rw [← kernel,Submodule.finrank_map_subtype_eq]
    exact Module.Dual.finrank_ker_add_one_of_ne_zero nonzero
  refine ⟨w.val,w.property,E,plane,codim,z,outside,t,onE,?_,aS⟩
  rw [restrictedPolarJacobian]
  have scale : (Matrix.of fun i j ↦ cubicMixedPolar F z (t i) (t j)) =
      (2*(z ⬝ᵥ y)) • (Matrix.of fun i j ↦ (u i).val ⬝ᵥ Q *ᵥ (u j).val) := Matrix.ext triple
  rw [scale,Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (by norm_num) nz)) gram

end DimensionGrowth
