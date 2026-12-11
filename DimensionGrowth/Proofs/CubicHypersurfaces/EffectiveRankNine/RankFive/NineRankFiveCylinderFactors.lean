/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFive.NineRankFiveCylinderDirection
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFive.NineRankFiveProductDescent
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFive.NineRankFiveSquareFlagRows
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import Mathlib.Algebra.MvPolynomial.Funext

/-! A nonzero homogeneous radical polar vanishing on the whole marked
hyperplane is either its square or the product with a distinct hyperplane. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem rankFive_zeroRestriction_factors {k : Type} [Field k] [Infinite k] [NeZero (2:k)]
    {F : Poly k 9} (hom : F.IsHomogeneous 3) (eff : effective F=9) {A S H : Submodule k (Vec k 9)}
    (flag : normalFlag F A S H 5) (width : finrank k S+3=9) (zero : ¬nonzeroRadicalRestriction F A H) :
    squareRadicalPolar F A H ∨ productRadicalPolar F A H := by
  obtain ⟨_,_,_,y,M,ny,_,hyper,_,_,dim⟩ := flag
  let l := dotProductEquiv k (Fin 9) y
  have nl : l≠0 := (dotProductEquiv k _).map_ne_zero_iff.mpr ny
  have ker : H=l.ker := by ext v;exact Set.ext_iff.mp hyper v
  obtain ⟨e,unit⟩ := (LinearMap.surjective_iff_ne_zero.mpr nl) 1
  let D := Fintype.linearCombination k (fun i ↦ pderiv i F)
  have vent : effective F+finrank k D.ker=9 := (vertex_kernel_rank F).2
  have kerzero : finrank k D.ker=0 := by omega
  have one : finrank k A=1 := by omega
  obtain ⟨u,hu,nz⟩ : ∃ u∈A,polar F u≠0 := by
    by_contra! gone
    have le := Submodule.finrank_mono (show A≤D.ker from fun x hx ↦ gone x hx)
    change finrank k A≤finrank k D.ker at le
    rw [one,kerzero] at le
    omega
  have nu : u≠0 := by rintro rfl;apply nz;simp [polar]
  let Q := polar F u
  have qh := cubicPolar_homogeneous hom u
  let a := (quadricHessian k 9 Q)*ᵥe
  let m := dotProductEquiv k _ a-eval e Q • l
  have factor (t : Vec k 9) : eval t Q=l t*m t := by
    have on : t+(-l t) • e∈H := by
      rw [ker];change l (t+(-l t) • e)=0;simp [unit]
    have vz : eval (t+(-l t) • e) Q=0 := by by_contra non;exact zero ⟨u,hu,_,on,non⟩
    have add := quadric_normalIncrement qh t ((-l t) • e)
    rw [vz,mulVec_smul,smul_dotProduct,smul_eq_mul,qh.eval_smul] at add
    change eval t Q=l t*((quadricHessian k 9 Q)*ᵥe ⬝ᵥ t-eval e Q*l t)
    linear_combination -add
  by_cases distinct : ∃ v∈H,m v≠0
  · exact Or.inr ⟨u,l,m,hu,nu,ker,distinct,factor⟩
  have proportional (t : Vec k 9) : m t=l t*m e := by
    have ht : t-l t • e∈H := by rw [ker];change l (t-l t • e)=0;simp [unit]
    have van : m (t-l t • e)=0 := by by_contra non;exact distinct ⟨_,ht,non⟩
    simpa only [map_sub,map_smul,smul_eq_mul,sub_eq_zero] using van
  have ne : m e≠0 := by
    intro z
    apply nz
    apply MvPolynomial.funext
    intro t
    change eval t Q=eval t 0
    rw [factor,proportional,z,mul_zero,mul_zero,map_zero]
  exact Or.inl ⟨u,l,m e,hu,nu,ker,ne,fun t ↦ by change eval t Q=_;rw [factor,proportional];ring⟩

end DimensionGrowth
