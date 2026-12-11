/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFive.NineRankFiveGeometricDirection
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals

/-! A homogeneous quadratic of rank at least three has a smooth
isotropic vector on every geometric hyperplane. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem quadricHyperplane_smoothIsotropic {K : Type} [Field K] [IsAlgClosed K] [NeZero (2:K)] {n : ℕ}
    (Q : Poly K n) (hom : Q.IsHomogeneous 2) (H : Submodule K (Vec K n)) (width : finrank K H+1=n)
    (high : 3≤(quadricHessian K n Q).rank) :
    ∃ z∈H,eval z Q=0 ∧ (quadricHessian K n Q)*ᵥz≠0 := by
  classical
  let D := (quadricHessian K n Q).mulVecLin
  let J := D.domRestrict H
  have all := D.finrank_range_add_finrank_ker
  rw [finrank_fin_fun,show finrank K D.range=(quadricHessian K n Q).rank from finrank_range_mulVecLin _] at all
  have sub := J.finrank_range_add_finrank_ker
  have ker : finrank K J.ker≤finrank K D.ker := by
    rw [show J=D.domRestrict H from rfl,LinearMap.ker_domRestrict,←Submodule.finrank_map_subtype_eq,Submodule.map_comap_subtype]
    exact Submodule.finrank_mono inf_le_right
  have two : 2≤finrank K J.range := by
    have eq := all.trans (width.symm.trans (congrArg (·+1) sub.symm))
    have budget := ((Nat.add_le_add_right high (finrank K D.ker)).trans_eq eq).trans
      (Nat.add_le_add_right (Nat.add_le_add_left ker (finrank K J.range)) 1)
    omega
  let b := finBasis K J.range
  let i : Fin (finrank K J.range) := ⟨0,by omega⟩
  let j : Fin (finrank K J.range) := ⟨1,by omega⟩
  have ne : i≠j := by intro e;have := congrArg Fin.val e;change 0=1 at this;omega
  obtain ⟨x,ex⟩ := (b i).property
  obtain ⟨y,ey⟩ := (b j).property
  have ny : D y.val≠0 := fun h ↦ b.ne_zero j (Subtype.ext (ey.symm.trans h))
  by_cases zero : eval y.val Q=0
  · exact ⟨y.val,y.property,zero,ny⟩
  have independent (r : K) : D (x.val+r • y.val)≠0 := by
    intro gone
    have relation : b i+r • b j=0 := Subtype.ext (by
      change (b i).val+r • (b j).val=0
      rw [←ex,←ey]
      change D x.val+r • D y.val=0
      simpa only [map_add,map_smul] using gone)
    have read := congrArg (fun t : J.range ↦ b.repr t i) relation
    simp [ne] at read
  let A := eval x.val Q
  let B := ((quadricHessian K n Q)*ᵥy.val) ⬝ᵥ x.val
  let C := eval y.val Q
  obtain ⟨s,sq⟩ := IsAlgClosed.exists_pow_nat_eq (B^2-4*A*C) (by decide : 0 < 2)
  let r := (s-B)/(2*C)
  have denom : 2*C≠0 := mul_ne_zero (NeZero.ne (2:K)) zero
  have root : A+r*B+r^2*C=0 := by
    dsimp only [r]
    field_simp [denom,show C≠0 from zero]
    linear_combination sq
  refine ⟨x.val+r • y.val,H.add_mem x.property (H.smul_mem r y.property),?_,independent r⟩
  rw [quadric_normalIncrement hom,mulVec_smul,smul_dotProduct,smul_eq_mul,hom.eval_smul]
  exact root

theorem radicalHessian_rank_le_two_of_noSmoothIsotropic {K : Type} [Field K] [IsAlgClosed K] [NeZero (2:K)] {n : ℕ}
    (F : Poly K n) (hom : F.IsHomogeneous 3) (A H : Submodule K (Vec K n)) (width : finrank K H+1=n)
    (missing : ¬geometricSmoothRadicalZero F A H) (u : Vec K n) (ua : u∈A) :
    (hessian F u).rank≤2 := by
  by_contra! high
  have nu : u≠0 := by
    intro z
    rw [z,←cubicHessianMap_apply hom,map_zero,Matrix.rank_zero] at high
    omega
  have eq : quadricHessian K n (polar F u)=hessian F u := cubicHessianMap_apply hom u
  obtain ⟨x,hx,zero,active⟩ := quadricHyperplane_smoothIsotropic (polar F u) (cubicPolar_homogeneous hom u) H width (eq ▸ high)
  exact missing ⟨u,ua,nu,x,hx,zero,eq ▸ active⟩

end DimensionGrowth
