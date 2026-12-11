/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Radicals.QuadricRadicalGeometricFactor
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicGround
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeBaseFreeFrame
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricExceptionalRadicalOutputs

/-! Base-free nets and the binary square conic cannot have a common
geometric hyperplane factor in the original radical polars. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem noCommonRadicalHyperplane_of_baseFree {k : Type} [Field k] {n : ℕ} {F : Poly k n} {A S : Submodule k (Vec k n)}
    (width : finrank k S+3=n) (free : baseFreeRadicalPolars F A S) : noCommonRadicalHyperplane F A S := by
  intro H dim _ van
  have sub : H≤S := fun x hx ↦ free x (fun a ha ↦ van a ha x hx)
  have bound := Submodule.finrank_mono sub
  omega

theorem noCommonRadicalHyperplane_of_conicAxis {k : Type} [Field k] [Infinite k] [NeZero (2:k)] {n R : ℕ}
    {F : Poly k n} (hom : F.IsHomogeneous 3) (full : effective F=n) {A S H : Submodule k (Vec k n)}
    (flag : normalFlag F A S H R) (width : finrank k S+3=n) (rank : finrank k A=3)
    (axis : transverseRadicalPolarKernel F A S) : noCommonRadicalHyperplane F A S := by
  intro J dim _ van
  have proper : J≠⊤ := by rintro rfl;rw [finrank_top,Module.finrank_fin_fun] at dim;omega
  obtain ⟨l,nl,sub⟩ := J.exists_le_ker_of_lt_top proper.lt_top
  have kd := Module.Dual.finrank_ker_add_one_of_ne_zero nl
  rw [Module.finrank_fin_fun] at kd
  have hyp : J=l.ker := Submodule.eq_of_le_of_finrank_eq sub (by omega)
  let a := (dotProductEquiv k (Fin n)).symm l
  have na : a≠0 := (dotProductEquiv k _).symm.map_ne_zero_iff.mpr nl
  have al : dotProductEquiv k (Fin n) a=l := (dotProductEquiv k _).apply_symm_apply _
  have all := quadricRadical_commonFactor_fullOutputs hom full flag width rank a na (fun u hu x hx ↦ van u hu x (hyp.symm ▸ (show x∈l.ker from by rw [←al];exact hx)))
  dsimp only at all
  rw [al] at all
  obtain ⟨v,nv,null⟩ := axis
  have translate (u : Vec k n) (hu : u∈A) (x : Vec k n) : eval (x+v) (polar F u)=eval x (polar F u) := by
    have diag (s : Vec k n) : s ⬝ᵥ hessian F u *ᵥ s=2*eval s (polar F u) := by
      rw [←cubicHessianMap_apply hom];exact (quadricHessian_spec (cubicPolar_homogeneous hom _)).2.2 s
    apply mul_left_cancel₀ (NeZero.ne (2:k))
    rw [←diag,←diag,mulVec_add,null u hu,add_zero,add_dotProduct,(hessian_isSymm F u).dotProduct_mulVec_comm (x:=v),null u hu,dotProduct_zero,add_zero]
  obtain ⟨u,hu,square⟩ := all.2 l all.1
  have eq := translate u hu 0
  rw [zero_add,square,square,map_zero,zero_mul] at eq
  have lv : l v=0 := (mul_self_eq_zero.mp eq)
  obtain ⟨g,gv,ker⟩ := S.exists_le_ker_of_notMem nv
  obtain ⟨b,hb,prod⟩ := all.2 g ker
  obtain ⟨x,nx⟩ := DFunLike.ne_iff.mp nl
  have eq := translate b hb x
  rw [prod,prod,map_add,map_add,lv,add_zero] at eq
  exact gv (add_eq_left.mp (mul_left_cancel₀ nx eq))

end DimensionGrowth
