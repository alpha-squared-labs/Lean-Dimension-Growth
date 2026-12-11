/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FourOutputs.FourTernaryProjectionPencil
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Each source line mapping to an image line determines a singular
centre matrix whose actual column space is the source plane. -/
public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k] [IsAlgClosed k]

theorem fourTernary_imageLine_centre (T : NormalForms k 3 4) (free : T.base=∅)
    (L : Vec k 6 →ₗ[k] Vec k 4) (values : ∀ x,L (sixTernarySquare x)=T.mapValue x)
    (W : Submodule k (Vec k 4)) (dim : finrank k W=2)
    (inside : (W : Set _)⊆zeroLocus k (vanishingIdeal k (Set.range T.mapValue))) :
    ∃ c∈L.ker,c≠0 ∧ (sixTernarySymmetric c).rank=2 ∧
      W=Submodule.span k (T.mapValue '' ((sixTernarySymmetric c).mulVecLin.range : Set _)) := by
  obtain ⟨A,two,on⟩ := T.fourTernary_sourceLine_of_imageLine free W dim inside
  have image : W=Submodule.span k (T.mapValue '' (A : Set _)) :=
    (Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr (by rintro _ ⟨x,hx,rfl⟩;exact on x hx))
      (dim ▸ T.baseFree_planeOutput_span free A two)).symm
  let E := (finBasisOfFinrankEq k A two).equivFun.symm
  let J := A.subtype.comp E.toLinearMap
  have inj : Function.Injective J := A.subtype_injective.comp E.injective
  obtain ⟨P,left⟩ := J.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have read (x : Vec k 2) : P.toMatrix' *ᵥ J x=x := by
    rw [P.toMatrix'_mulVec];exact DFunLike.congr_fun left x
  let e : Fin 3 → Vec k 2 := ![![1,0],![0,1],![1,1]]
  let q (i : Fin 3) := sixTernarySquare (J (e i))
  let S := Fintype.linearCombination k q
  have pull (i : Fin 3) : P.toMatrix' * sixTernarySymmetric (q i) * P.toMatrix'ᵀ=vecMulVec (e i) (e i) := by
    rw [show q i=sixTernarySquare (J (e i)) from rfl,sixTernarySymmetric_square,mul_vecMulVec,
      vecMulVec_mul,vecMul_transpose,read]
  have nonsingular : Function.Injective S := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (by
    intro a van
    have test := congrArg (fun c : Vec k 6 ↦ P.toMatrix' * sixTernarySymmetric c * P.toMatrix'ᵀ) van
    change _=P.toMatrix'*sixTernarySymmetric 0*P.toMatrix'ᵀ at test
    simp only [S,Fintype.linearCombination_apply,map_sum,map_smul,Matrix.mul_sum,Matrix.sum_mul,
      Matrix.mul_smul,Matrix.smul_mul,pull,map_zero,Matrix.mul_zero,Matrix.zero_mul] at test
    have atEntry (i j : Fin 2) := congrFun (congrFun test i) j
    have a₀ := atEntry 0 0
    have a₁ := atEntry 1 1
    have a₂ := atEntry 0 1
    simp [e,Fin.sum_univ_succ,Matrix.vecMulVec] at a₀ a₁ a₂
    funext i;fin_cases i <;> simp_all))
  let D := L.comp S
  have cap : D.range≤W := by
    rintro _ ⟨a,rfl⟩
    change L (∑ i,a i • q i)∈W
    rw [map_sum]
    exact W.sum_mem (fun i _ ↦ (map_smul L (a i) (q i)).symm ▸ W.smul_mem _ (values (J (e i)) ▸ on _ (E (e i)).property))
  have rank := D.finrank_range_add_finrank_ker
  rw [finrank_fin_fun] at rank
  have low : finrank k D.range≤2 := (Submodule.finrank_mono cap).trans_eq dim
  obtain ⟨a,ha,na⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp
    (show 1≤finrank k D.ker by change finrank k D.range+finrank k D.ker=3 at rank;omega))
  let c := S a
  have nc : c≠0 := fun eq ↦ na (nonsingular (eq.trans S.map_zero.symm))
  have lower := fourTernary_projectionPencil_rank T free L values c ha nc
  have range : (sixTernarySymmetric c).mulVecLin.range≤A := by
    rintro _ ⟨x,rfl⟩
    change sixTernarySymmetric (∑ i,a i • q i) *ᵥ x∈A
    rw [map_sum,Matrix.sum_mulVec]
    apply A.sum_mem
    intro i _
    rw [map_smul,Matrix.smul_mulVec,show q i=sixTernarySquare (J (e i)) from rfl,sixTernarySymmetric_square,vecMulVec_mulVec,op_smul_eq_smul]
    exact A.smul_mem _ (A.smul_mem _ (E (e i)).property)
  have width := finrank_range_mulVecLin (sixTernarySymmetric c)
  have lim : (sixTernarySymmetric c).rank≤2 := width.symm.le.trans ((Submodule.finrank_mono range).trans_eq two)
  have equal := Submodule.eq_of_le_of_finrank_le range (two ▸ width.symm ▸ lower)
  exact ⟨c,ha,nc,lim.antisymm lower,by rw [equal,image]⟩

end DimensionGrowth
