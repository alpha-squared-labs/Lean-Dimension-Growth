/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreSectionPolars
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.TangentCubicPlanes
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! The two polar conditions on the rank-one hyperplane determine
the complete restrictions of the quadrics to all five coordinates
of that hyperplane. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k]

omit [CharZero k] in
private theorem segrePolarRealization {n : ℕ} {Q : Poly k n} (hom : Q.IsHomogeneous 2) :
    ∃ T : QuadricPolar Q,∀ w x,T.form w x=eval x (polar Q w) := by
  obtain ⟨A,sym,rows,diag⟩ := quadric_gradient hom
  let T : QuadricPolar Q := ⟨A.toBilin',Matrix.isSymm_toBilin'_iff_isSymm.mpr sym,
    fun x ↦ (Matrix.toBilin'_apply' ..).trans (diag x)⟩
  refine ⟨T,fun w x ↦ ?_⟩
  have grad : gradientAt Q x=A *ᵥ x := funext fun i ↦ by
    change eval x (pderiv i Q)=_
    rw [rows]
    simp [linForm,Matrix.mulVec,dotProduct]
  rw [eval_polar_eq_dot_gradient,grad]
  exact Matrix.toBilin'_apply' ..

private theorem segreQuadric_difference {n : ℕ} {Q : Poly k n} (T : QuadricPolar Q) (x y : Vec k n)
    (orth : T.form (x+y) (x-y)=0) : eval x Q=eval y Q := by
  simp only [map_add,map_sub,LinearMap.add_apply,T.diagonal,T.symm.eq y x] at orth
  linear_combination orth/2

private theorem segreBinaryFactors [IsAlgClosed k] (a b c : k) :
    ∃ l m : Dual k (Vec k 3),∀ u : Vec k 3,a*(u 1)^2+b*(u 1)*(u 2)+c*(u 2)^2=l u*m u := by
  let X : Dual k (Vec k 3) := LinearMap.proj 1
  let Y : Dual k (Vec k 3) := LinearMap.proj 2
  by_cases z : a=0
  · refine ⟨Y,b • X + c • Y,fun u ↦ ?_⟩
    change _=u 2*(b*u 1+c*u 2)
    rw [z]; ring
  obtain ⟨d,root⟩ := IsAlgClosed.exists_pow_nat_eq (b^2-4*a*c) (by decide : 0<2)
  refine ⟨a • X + ((b+d)/2) • Y,X+((b-d)/(2*a)) • Y,fun u ↦ ?_⟩
  change _=(a*u 1+((b+d)/2)*u 2)*(u 1+((b-d)/(2*a))*u 2)
  field_simp [z]
  linear_combination (u 2)^2*root

/-- The residual quadric whose polars vanish on all bottom rows has a
product of two linear forms in the upper row on the whole hyperplane. -/
theorem segreThreefold_rowQuadric [IsAlgClosed k] (M : Vec k 6 ≃ₗ[k] Matrix (Fin 2) (Fin 3) k)
    {Q : Poly k 6} (hom : Q.IsHomogeneous 2)
    (row : ∀ w : Vec k 6,M w 0 0=0 → ∀ b : Vec k 3,eval (M.symm (of ![(0 : Vec k 3),b])) (polar Q w)=0) :
    ∃ l m : Dual k (Vec k 3),∀ x : Vec k 6,M x 0 0=0 → eval x Q=l (M x 0)*m (M x 0) := by
  obtain ⟨T,actual⟩ := segrePolarRealization hom
  let e (j : Fin 3) := M.symm (single 0 j 1)
  obtain ⟨l,m,fact⟩ := segreBinaryFactors (eval (e 1) Q) (T.form (e 1) (e 2)) (eval (e 2) Q)
  refine ⟨l,m,fun x hw ↦ ?_⟩
  let a := M x 0
  let b := M x 1
  let y := M.symm (of ![a,(0:Vec k 3)])
  have proj : M y=of ![a,(0:Vec k 3)] := M.apply_symm_apply _
  have diff : x-y=M.symm (of ![(0:Vec k 3),b]) := by
    apply M.injective
    rw [map_sub,proj,M.apply_symm_apply]
    ext i j
    fin_cases i <;> simp [a,b]
  have linear : y=a 1 • e 1+a 2 • e 2 := by
    apply M.injective
    rw [proj,map_add,map_smul,map_smul]
    simp only [e,M.apply_symm_apply]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a,hw,Matrix.single]
  have hw' : M (x+y) 0 0=0 := by simp [map_add,proj,a,hw]
  have eq := segreQuadric_difference T x y (by rw [diff,actual]; exact row (x+y) hw' b)
  rw [eq,←fact,linear]
  have diag := T.diagonal (a 1 • e 1+a 2 • e 2)
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,T.diagonal,T.symm.eq (e 2) (e 1)] at diag
  change eval _ Q=_*(a 1)^2+_*a 1*a 2+_*(a 2)^2
  linear_combination -diag/2

/-- Vanishing of the complementary polars on the zero-first-column
rank-one locus forces a scalar square of the bottom-left entry on the
whole five-dimensional hyperplane. -/
theorem segreThreefold_columnQuadric (M : Vec k 6 ≃ₗ[k] Matrix (Fin 2) (Fin 3) k)
    {Q : Poly k 6} (hom : Q.IsHomogeneous 2)
    (col : ∀ w : Vec k 6,M w 0 0=0 → ∀ (u : Vec k 2) (v : Vec k 3),v 0=0 →
      eval (M.symm (vecMulVec u v)) (polar Q w)=0) :
    ∃ c : k,∀ x : Vec k 6,M x 0 0=0 → eval x Q=c*(M x 1 0)^2 := by
  obtain ⟨T,actual⟩ := segrePolarRealization hom
  let e := M.symm (single 1 0 1)
  refine ⟨eval e Q,fun x hw ↦ ?_⟩
  let a := M x 0
  let b : Vec k 3 := M x 1-Pi.single 0 (M x 1 0)
  let y := M x 1 0 • e
  have proj : M y=M x 1 0 • single 1 0 1 := by rw [show y=_ from rfl,map_smul]; simp [e]
  have b0 : b 0=0 := by simp [b]
  have diff : x-y=M.symm (vecMulVec (![1,0]:Vec k 2) a)+M.symm (vecMulVec (![0,1]:Vec k 2) b) := by
    apply M.injective
    rw [map_sub,proj,map_add,M.apply_symm_apply,M.apply_symm_apply]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [a,b,vecMulVec,Pi.single_apply,Matrix.single]
  have hw' : M (x+y) 0 0=0 := by simp [map_add,proj,hw,Matrix.single]
  rw [segreQuadric_difference T x y (by rw [diff,map_add,actual,actual,col (x+y) hw' _ a hw,col (x+y) hw' _ b b0,add_zero])]
  change eval (M x 1 0 • e) Q=_
  rw [hom.eval_smul,mul_comm]

end DimensionGrowth
