/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothCubicRestrictions
import all DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothCubicRestrictions
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceGeometry
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicPencilPlanes
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.Trace

/-! A smooth cubic surface common to the full ternary determinant
and its trace hyperplanes, up to determinant-one row and column
operations. It supplies a four-variable block for the diagonal
estimate of the determinant and hyperplane-section counts. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k]

@[expose] def determinantSurface (k : Type) [Field k] : Poly k 4 :=
  X 0*X 1*(X 0+X 1)+X 2*X 3*(X 2+X 3)

private def surfaceMatrix : Vec k 4 →ₗ[k] Mat k 3 where
  toFun x := !![0,x 0,x 2; x 3,0,x 1; x 0+x 1,x 2+x 3,0]
  map_add' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' c x := by ext i j; fin_cases i <;> fin_cases j <;> simp [mul_add,smul_eq_mul]

private theorem surfaceMatrix_det (x : Vec k 4) :
    (surfaceMatrix x).det=eval x (determinantSurface k) := by
  simp [surfaceMatrix,determinantSurface,Matrix.det_fin_three]

/-- Squarefreeness of each binary cubic forces both pairs of
coordinates to vanish at a critical point, also in characteristic two. -/
theorem determinantSurface_smooth [NeZero (3:k)] :
    singularCone (determinantSurface k)⊆{0} := by
  intro x hx
  have pair (a b : k) (db : b*(2*a+b)=0) (da : a*(a+2*b)=0) : a=0 ∧ b=0 := by
    rcases mul_eq_zero.mp db with bz|eq
    · simpa [bz] using da
    rcases mul_eq_zero.mp da with az|eq'
    · exact ⟨az,by simpa [az] using eq⟩
    have three : (3:k)*a=0 := by linear_combination 2*eq-eq'
    have az := (mul_eq_zero.mp three).resolve_left (NeZero.ne (3:k))
    exact ⟨az,by simpa [az] using eq⟩
  have first := hx.2 (0:Fin 4)
  have second := hx.2 (1:Fin 4)
  have third := hx.2 (2:Fin 4)
  have fourth := hx.2 (3:Fin 4)
  simp [determinantSurface,pderiv_X] at first second third fourth
  obtain ⟨a,b⟩ := pair (x 0) (x 1) (by linear_combination first) (by linear_combination second)
  obtain ⟨c,d⟩ := pair (x 2) (x 3) (by linear_combination third) (by linear_combination fourth)
  exact funext fun i ↦ by fin_cases i <;> assumption

/-- The trace normal is arbitrary. Over its own field a determinant-one
change of rows and columns moves the explicit surface into its kernel. -/
theorem determinantTrace_surfaceFrame (N : Mat k 3) :
    ∃ J : Vec k 4 →ₗ[k] Mat k 3, Function.Injective J ∧
      ∀ x, (N*J x).trace=0 ∧ (J x).det=eval x (determinantSurface k) := by
  obtain ⟨l,r,d,diag⟩ := Matrix.Pivot.exists_list_transvec_mul_mul_list_transvec_eq_diagonal N
  let U := (r.map TransvectionStruct.toMatrix).prod
  let V := (l.map TransvectionStruct.toMatrix).prod
  have unitU : U.det=1 := TransvectionStruct.det_toMatrix_prod r
  have unitV : V.det=1 := TransvectionStruct.det_toMatrix_prod l
  let J : Vec k 4 →ₗ[k] Mat k 3 := {
    toFun := fun x ↦ U*(surfaceMatrix x)*V
    map_add' := fun x y ↦ by rw [map_add,mul_add,add_mul]
    map_smul' := fun c x ↦ by simp }
  have uU : IsUnit U := (Matrix.isUnit_iff_isUnit_det _).mpr (unitU ▸ isUnit_one)
  have uV : IsUnit V := (Matrix.isUnit_iff_isUnit_det _).mpr (unitV ▸ isUnit_one)
  refine ⟨J,?_,?_⟩
  · intro x y eq
    have same := uU.mul_right_inj.mp (uV.mul_left_inj.mp (show U*surfaceMatrix x*V=U*surfaceMatrix y*V from eq))
    funext i
    fin_cases i
    · exact congrFun (congrFun same 0) 1
    · exact congrFun (congrFun same 1) 2
    · exact congrFun (congrFun same 0) 2
    · exact congrFun (congrFun same 1) 0
  · intro x
    change (N*(U*surfaceMatrix x*V)).trace=0 ∧ (U*surfaceMatrix x*V).det=_
    constructor
    · rw [←Matrix.mul_assoc,Matrix.trace_mul_comm _ V,←Matrix.mul_assoc,←Matrix.mul_assoc,diag]
      simp [Matrix.trace,Matrix.diag,Fin.sum_univ_three,surfaceMatrix]
    · rw [det_mul,det_mul,unitU,unitV,one_mul,mul_one,surfaceMatrix_det]

/-- Lift the explicit surface through the quotient by an arbitrary vertex. -/
theorem detHigh_surfaceFrame [Infinite k] {n : ℕ} {F : Poly k n} (model : detHigh F) :
    ∃ W : Vec k 4 →ₗ[k] Vec k n, Function.Injective W ∧
      linearPullback W F = determinantSurface k := by
  obtain ⟨N,L,range,ev⟩ : ∃ (N : Mat k 3) (L : Vec k n →ₗ[k] Mat k 3),
      Set.range L={M | (N*M).trace=0} ∧ ∀ x, eval x F=(L x).det := by
    rcases model with ⟨L,onto,ev⟩|⟨N,L,_,range,ev⟩|⟨N,L,_,range,ev⟩
    · exact ⟨0,L,by simp [Set.range_eq_univ.mpr onto],ev⟩
    · exact ⟨N,L,range,ev⟩
    · exact ⟨N,L,range,ev⟩
  obtain ⟨J,inj,surface⟩ := determinantTrace_surfaceFrame N
  let T := J.codRestrict L.range fun x ↦ (show J x∈Set.range L from range ▸ (surface x).1)
  obtain ⟨R,right⟩ := L.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr L.surjective_rangeRestrict)
  let W := R.comp T
  have lift (x : Vec k 4) : L (W x)=J x := congrArg Subtype.val (DFunLike.congr_fun right (T x))
  have winj : Function.Injective W := fun x y eq ↦ inj ((lift x).symm.trans ((congrArg L eq).trans (lift y)))
  have polyEq : linearPullback W F=determinantSurface k := MvPolynomial.funext fun x ↦ by
    rw [eval_linearPullback,ev,lift,(surface x).2]
  exact ⟨W,winj,polyEq⟩

/-- Every geometric determinant model and every trace section in `Claim.determinantAndSections`
has a smooth four-variable cubic restriction, with any vertex. -/
theorem detHigh_smoothFour [IsAlgClosed k] [NeZero (3:k)] {n : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous 3) (model : detHigh F) : smoothRestriction F 4 := by
  obtain ⟨W,inj,sectionEq⟩ := detHigh_surfaceFrame model
  exact smoothRestriction_of_linearMap (m:=3) hom W inj (sectionEq ▸ determinantSurface_smooth)

/-- The singular cone projects finitely along this four-space. Its
dimension bound is in the original variables, including all vertex directions. -/
theorem detHigh_singularCone_dim [IsAlgClosed k] [NeZero (3:k)] {n : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous 3) (model : detHigh F) : dimAtMost (singularCone F) (n-4:ℕ) := by
  obtain ⟨W,inj,sectionEq⟩ := detHigh_surfaceFrame model
  let U := LinearMap.range W
  have rank : finrank k U = 4 := (LinearMap.finrank_range_of_inj inj).trans (finrank_fin_fun k)
  have dim := U.finrank_quotient_add_finrank
  rw [rank,finrank_fin_fun] at dim
  let b := finBasisOfFinrankEq k (Vec k n ⧸ U) (show finrank k (Vec k n ⧸ U) = n-4 by omega)
  let q := b.equivFun.toLinearMap.comp U.mkQ
  let L (i : Fin (n-4)) := linForm (q.toMatrix' i)
  apply dimAtMost_of_affineDim_le
  apply singularCone_dimension_of_projection hom L (fun i ↦
    (homogeneousSubmodule (Fin n) k 1).sum_mem fun j _ ↦ (isHomogeneous_X k j).C_mul _)
  intro x hx van
  have zero : q x = 0 := by
    rw [←q.toMatrix'_mulVec x]
    funext i
    simpa [L,linForm,mulVec,dotProduct] using van i
  have inside : x ∈ U := (Submodule.Quotient.mk_eq_zero U).mp (b.equivFun.map_eq_zero_iff.mp zero)
  obtain ⟨u,rfl⟩ := inside
  have singular := singularPullback W hx
  rw [sectionEq] at singular
  rw [show u=0 from determinantSurface_smooth singular,map_zero]

end DimensionGrowth
