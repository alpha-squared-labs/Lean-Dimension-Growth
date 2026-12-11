/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldSmoothQuadricImage
import all DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldSingularPlaneOrthogonal
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagSingularFibres
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.TangentCubicPlanes
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! Saturation of the original cubic Hessian along an entire affine
free-coefficient fibre forces its normal projective tangent lines to
stay in the fibres of the quadratic output map. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k] {n t f : ℕ}

private theorem maximalMixed_hessianOnKernel {F : Poly k n} (hom : F.IsHomogeneous 3)
    (on : ∀ x,eval x F=0 → (hessian F x).rank≤6) (M : NormalForms k t f)
    (L : Vec k n →ₗ[k] Vec k f × Vec k t) (onto : Function.Surjective L)
    (values : ∀ x,eval x F=dot (L x).1 (M.mapValue (L x).2)+eval (L x).2 M.residual)
    (x v : Vec k n) (root : eval x F=0) (rank : 3≤(jacobian M.outputs (L x).2).rank)
    (tangent : ∀ i,eval (L x).2 (polar (M.outputs i) (L v).2)=0) : v ⬝ᵥ hessian F x *ᵥ v=0 := by
  classical
  let H := hessian F x
  let U := ((LinearMap.snd k (Vec k f) (Vec k t)).comp L).ker
  obtain ⟨J,right⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have inv (y) : L (J y)=y := DFunLike.congr_fun right y
  let u (i : Fin f) := J ((Pi.single i 1 : Vec k f),0)
  let w (i : Fin t) := J ((0 : Vec k f),Pi.single i 1)
  let read := LinearMap.pi fun i ↦ dotProductEquiv k (Fin n) (w i)
  have free (i) : u i∈U := congrArg Prod.snd (inv _)
  have cols : Submodule.span k (Set.range (jacobian M.outputs (L x).2).row)≤(U.map H.mulVecLin).map read := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine ⟨_,Submodule.mem_map_of_mem (free i),funext fun j ↦ ?_⟩
    change dot (w j) (H*ᵥu i)=_
    rw [normalModel_mixedPair hom M L values x (u i) (w j) (congrArg Prod.snd (inv _)),
      show (L (w j)).2=Pi.single j 1 from congrArg Prod.snd (inv _),eval_polar_eq_dot_gradient]
    have eq : ∑ h,(L (u i)).1 h • M.outputs h=M.outputs i := by simp [u,inv,Pi.single_apply,ite_smul]
    rw [eq]; exact single_one_dotProduct _ _
  have low := (Submodule.finrank_mono cols).trans (Submodule.finrank_map_le ..)
  rw [(jacobian M.outputs (L x).2).finrank_span_range_row] at low
  have iso (a) (ha : a∈U) (b) (hb : b∈U) : b ⬝ᵥ H *ᵥ a=0 := by
    change dot b (hessian F x*ᵥa)=0
    rw [normalModel_mixedPair hom M L values x a b ha,show (L b).2=0 from hb]
    simp [polar]
  have ortho (a) (ha : a∈U) : v ⬝ᵥ H *ᵥ a=0 := by
    change dot v (hessian F x*ᵥa)=0
    rw [normalModel_mixedPair hom M L values x a v ha]
    let D : Poly k t →ₗ[k] Poly k t := ∑ j,(L v).2 j • (pderiv j).toLinearMap
    have der (q : Poly k t) : polar q (L v).2=D q := by simp [D,polar]
    rw [der,map_sum,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [map_smul,smul_eq_C_mul,map_mul,←der,tangent,mul_zero]
  by_contra active
  have high := hessian_extraDiagonal H (hessian_isSymm F x) U iso v ortho active
  have small : H.rank≤6 := on x root
  omega

/-- At a rank-three normal point the image of each Jacobian kernel
direction under the original quadratic map lies on the very same
target line. Varying the free coefficient along the cubic is essential. -/
theorem normalModel_tangentValue {F : Poly k n} (hom : F.IsHomogeneous 3)
    (on : ∀ x,eval x F=0 → (hessian F x).rank≤6) (M : NormalForms k t f) (model : M.hasModel F)
    (z w : Vec k t) (j : Fin f) (nonzero : M.mapValue z j≠0) (rank : 3≤(jacobian M.outputs z).rank)
    (tangent : ∀ i,eval z (polar (M.outputs i) w)=0) : ∃ d : k,M.mapValue w=d • M.mapValue z := by
  obtain ⟨L,onto,values⟩ := model
  change ∀ x,eval x F=dot (L x).1 (M.mapValue (L x).2)+eval (L x).2 M.residual at values
  let b := (-eval z M.residual/M.mapValue z j) • (Pi.single j 1 : Vec k f)
  obtain ⟨x,hx⟩ := onto (b,z)
  obtain ⟨v,hv⟩ := onto ((0 : Vec k f),w)
  have zw : (L v).2=w := congrArg Prod.snd hv
  have ground : b ⬝ᵥ M.mapValue z+eval z M.residual=0 := by
    change ((-eval z M.residual/M.mapValue z j) • Pi.single j 1) ⬝ᵥ M.mapValue z+_=0
    rw [smul_dotProduct,single_one_dotProduct,smul_eq_mul,div_mul_cancel₀ _ nonzero,neg_add_cancel]
  have root : eval x F=0 := by rw [values,hx]; exact ground
  have atPoint (p : Vec k n) (zp : (L p).2=z) (hp : eval p F=0) : v ⬝ᵥ hessian F p *ᵥ v=0 :=
    maximalMixed_hessianOnKernel hom on M L onto values p v hp (zp ▸ rank) (by simpa only [zp,zw] using tangent)
  have linear (r : Vec k f) (orth : r ⬝ᵥ M.mapValue z=0) : r ⬝ᵥ M.mapValue w=0 := by
    obtain ⟨u,hu⟩ := onto (r,(0 : Vec k t))
    have base : (L (x+u)).2=z := by rw [map_add,hx,hu,Prod.snd_add,add_zero]
    have root' : eval (x+u) F=0 := by
      rw [values,base,map_add,hx,hu,Prod.fst_add]
      change (b+r) ⬝ᵥ M.mapValue z+_=0
      rw [add_dotProduct,orth,add_zero,ground]
    have a := atPoint x (congrArg Prod.snd hx) root
    have add := atPoint (x+u) base root'
    rw [←cubicHessianMap_apply hom,map_add,cubicHessianMap_apply hom,cubicHessianMap_apply hom,
      add_mulVec,dotProduct_add,a,zero_add,cubicHessian_triple_swap hom,cubicHessian_mul_self hom,
      dotProduct_smul,smul_eq_mul] at add
    have d : eval v (polar F u)=0 := (eval_polar_eq_dot_gradient F u v).trans
      ((mul_eq_zero.mp add).resolve_left (by norm_num))
    rw [normalModel_freePolar M L values u (congrArg Prod.snd hu),eval_linearPullback,show (L u).1=r from congrArg Prod.fst hu] at d
    change eval (L v).2 (∑ h,r h • M.outputs h)=0 at d
    simpa only [zw,map_sum,smul_eq_C_mul,map_mul,eval_C,NormalForms.mapValue,dotProduct] using d
  refine ⟨M.mapValue w j/M.mapValue z j,funext fun i ↦ ?_⟩
  let r := (M.mapValue z j) • (Pi.single i 1 : Vec k f) - (M.mapValue z i) • (Pi.single j 1 : Vec k f)
  have pair (y : Vec k t) : r ⬝ᵥ M.mapValue y=M.mapValue z j*M.mapValue y i-M.mapValue z i*M.mapValue y j := by
    simp only [r,sub_dotProduct,smul_dotProduct,single_one_dotProduct,smul_eq_mul]
  have eq := linear r (by rw [pair,mul_comm,sub_self])
  rw [pair,sub_eq_zero] at eq
  change M.mapValue w i=M.mapValue w j/M.mapValue z j*M.mapValue z i
  field_simp [nonzero]
  linear_combination eq

private theorem quadratic_value_on_tangent {Q : Poly k t} (hom : Q.IsHomogeneous 2) (z w : Vec k t)
    (van : eval z (polar Q w)=0) (a b : k) : eval (a • z+b • w) Q=a^2*eval z Q+b^2*eval w Q := by
  let A := quadricHessian k t Q
  obtain ⟨sym,rows,_⟩ := quadricHessian_spec hom
  have grad : gradientAt Q z=A*ᵥz := by
    funext i; change eval z (pderiv i Q)=_; rw [rows]; simp [A,linForm,Matrix.mulVec,dotProduct]
  have cross : (A*ᵥw) ⬝ᵥ z=0 := by
    rw [dotProduct_comm,sym.dotProduct_mulVec_comm,←grad]
    exact (eval_polar_eq_dot_gradient Q w z).symm.trans van
  rw [quadric_normalIncrement hom,hom.eval_smul,hom.eval_smul,mulVec_smul,smul_dotProduct,dotProduct_smul]
  change a^2*eval z Q + b*(a*((A*ᵥw) ⬝ᵥ z))+_= _
  rw [cross,mul_zero,mul_zero,add_zero]

/-- The full projective line spanned by the normal point and its affine
Jacobian kernel maps to one projective target, apart from base points
where all coordinates vanish. The single binary quadratic gives their
scheme-theoretic degree-two divisor on the line. -/
theorem normalModel_tangentLine {F : Poly k n} (hom : F.IsHomogeneous 3)
    (on : ∀ x,eval x F=0 → (hessian F x).rank≤6) (M : NormalForms k t f) (model : M.hasModel F)
    (z w : Vec k t) (j : Fin f) (nonzero : M.mapValue z j≠0) (rank : 3≤(jacobian M.outputs z).rank)
    (tangent : ∀ i,eval z (polar (M.outputs i) w)=0) :
    ∃ d : k,∀ a b : k,M.mapValue (a • z+b • w)=(a^2+d*b^2) • M.mapValue z := by
  obtain ⟨d,factor⟩ := normalModel_tangentValue hom on M model z w j nonzero rank tangent
  refine ⟨d,fun a b ↦ funext fun i ↦ ?_⟩
  have value := quadratic_value_on_tangent (M.quadratic i) z w (tangent i) a b
  change eval (a • z+b • w) (M.outputs i)=(a^2+d*b^2)*M.mapValue z i
  rw [value,show eval w (M.outputs i)=d*M.mapValue z i from congrFun factor i]
  change a^2*M.mapValue z i+_= _
  ring

end DimensionGrowth
