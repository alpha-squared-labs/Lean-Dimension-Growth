/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineRankTwoStandardFrame
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineOppositeDisplacements
import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeRankStrata
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothBlockOppositeHigh

/-! The complement of the rank-two quadric base line is intrinsic. Its
inverse image is exactly the rank-at-least-six locus of the cubic Hessian,
including when the coefficient space is initially geometric. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.SingleLineOrdinaryRuling
variable {k : Type} [Field k]

private theorem rankTwoJacobian (p : Vec k 4) :
    jacobian (rankTwoForms k) p=!![2*p 0,0,0,0; p 1,p 0,0,0; 0,2*p 1,0,0; p 2,p 3,p 0,p 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [jacobian,rankTwoForms,Derivation.leibniz,pderiv_X,smul_eq_mul]

private theorem rankTwoJacobian_high [NeZero (2:k)] (p : Vec k 4) (live : p 0≠0 ∨ p 1≠0) :
    3≤(jacobian (rankTwoForms k) p).rank := by
  let A := jacobian (rankTwoForms k) p
  rcases live with a|b
  · let r : Fin 3 → Fin 4 := ![0,1,3]
    let s : Fin 3 → Fin 4 := ![0,1,2]
    have nonzero : (A.submatrix r s).det≠0 := by
      rw [det_fin_three]
      simp [A,r,s,rankTwoJacobian,submatrix_apply,a,NeZero.ne (2:k)]
    simpa only [rank_of_det_ne_zero nonzero,Fintype.card_fin] using A.rank_submatrix_le r s
  · let r : Fin 3 → Fin 4 := ![1,2,3]
    let s : Fin 3 → Fin 4 := ![0,1,3]
    have nonzero : (A.submatrix r s).det≠0 := by
      rw [det_fin_three]
      simp [A,r,s,rankTwoJacobian,submatrix_apply,b,NeZero.ne (2:k)]
    simpa only [rank_of_det_ne_zero nonzero,Fintype.card_fin] using A.rank_submatrix_le r s

/-- The first three coefficient axes lie in the Hessian kernel on the
base line. Off that line the mixed block contributes three pairs. -/
theorem rankTwo_hessianMask [Infinite k] [NeZero (2:k)] (F : Poly k 8) (hom : F.IsHomogeneous 3)
    (G : Poly k 4) (hg : G.IsHomogeneous 3)
    (e : Vec k 8 ≃ₗ[k] (Vec k 4 × Vec k 4))
    (form : ∀ x,eval x F=dot (e x).1 ((rankTwoNormal G hg).mapValue (e x).2)+eval (e x).2 G) (x : Vec k 8) :
    6≤(hessian F x).rank ↔ (e x).2 0≠0 ∨ (e x).2 1≠0 := by
  classical
  let M := rankTwoNormal G hg
  let Z := hessian F x
  constructor
  · intro high
    by_contra! off
    let j : Fin 3 → Fin 4 := Fin.castSucc
    let axes (i : Fin 3) := e.symm (Pi.single (j i) 1,0)
    have kernel (i : Fin 3) : axes i∈Z.mulVecLin.ker := by
      apply _root_.funext
      intro l
      have h := normalModel_freeHessianColumn M F hom e form x (j i) (Pi.single l 1)
      change Pi.single l 1 ⬝ᵥ Z *ᵥ axes i=((jacobian (rankTwoForms k) (e x).2)*ᵥ _) (j i) at h
      rw [single_one_dotProduct,rankTwoJacobian] at h
      fin_cases i <;> simpa [j,mulVec,dotProduct,Fin.sum_univ_four,off.1,off.2] using h
    let b (i : Fin 3) : Z.mulVecLin.ker := ⟨axes i,kernel i⟩
    have independent : LinearIndependent k b := by
      refine Fintype.linearIndependent_iff.mpr fun c zero i ↦ ?_
      let L := (LinearMap.proj (j i) : Vec k 4 →ₗ[k] k).comp
        ((LinearMap.fst k _ _).comp (e.toLinearMap.comp Z.mulVecLin.ker.subtype))
      have applyB (t) : L (b t)=(Pi.single (j t) (1:k) : Vec k 4) (j i) := congrArg (fun v : Vec k 4 × Vec k 4 ↦ v.1 (j i)) (e.apply_symm_apply (Pi.single (j t) 1,0))
      simpa [map_sum,map_smul,applyB,Pi.single_apply,j] using congrArg L zero
    have dim := independent.fintype_card_le_finrank
    have rank := Z.mulVecLin.finrank_range_add_finrank_ker
    rw [finrank_range_mulVecLin,finrank_fin_fun] at rank
    change 3≤finrank k Z.mulVecLin.ker at dim
    change 6≤Z.rank at high
    omega
  · intro live
    have lower := normalModel_displacementCrossRank M F hom e form x
    have jac := rankTwoJacobian_high (e x).2 live
    change 2*(jacobian (rankTwoForms k) (e x).2).rank≤(hessian F x).rank at lower
    omega

end DimensionGrowth.SingleLineOrdinaryRuling
