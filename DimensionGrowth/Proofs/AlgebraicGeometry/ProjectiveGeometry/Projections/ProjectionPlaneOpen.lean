/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.BirationalPlaneSections
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.SecantFrameTests
public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.PlaneChartHeights
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.ContainedSpacePluckerIncidence

/-! Transfer a test on four-dimensional source frames to a chart of planes
in the target of a projection with a one-dimensional kernel. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n m a r : ℕ}

private def liftPlaneCoordinates (c : Vec k n) (R : Vec k m →ₗ[k] Vec k n) (V : Vec k 3 →ₗ[k] Vec k m) :
    Vec k 4 →ₗ[k] Vec k n where
  toFun x := x 0 • c + R (V (Fin.tail x))
  map_add' x y := by
    change (x 0 + y 0) • c + R (V (Fin.tail x + Fin.tail y)) = _
    rw [add_smul,map_add,map_add]; abel
  map_smul' t x := by
    change (t*x 0) • c + R (V (t • Fin.tail x)) = t • _
    rw [mul_smul,map_smul,map_smul,smul_add]

private theorem liftPlane_range (L : Vec k n →ₗ[k] Vec k m) (R : Vec k m →ₗ[k] Vec k n)
    (right : ∀ y, L (R y) = y) (c : Vec k n) (nc : c ≠ 0) (ker : L.ker = k ∙ c)
    (V : Vec k 3 →ₗ[k] Vec k m) (inj : Function.Injective V) :
    let U := liftPlaneCoordinates c R V
    Function.Injective U ∧ ∀ x, x∈U.range ↔ L x∈V.range := by
  let U := liftPlaneCoordinates c R V
  have zero : L c = 0 := (show c ∈ L.ker from ker ▸ Submodule.mem_span_singleton_self c)
  have projected (x : Vec k 4) : L (U x) = V (Fin.tail x) := by
    change L (x 0 • c + R (V (Fin.tail x))) = _
    rw [map_add,map_smul,zero,smul_zero,zero_add,right]
  refine ⟨LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun x hx ↦ ?_),fun x ↦ ⟨?_,?_⟩⟩
  · have vanish : U x=0 := hx
    have tail : Fin.tail x=0 := inj ((projected x).symm.trans ((congrArg L vanish).trans ((map_zero L).trans (map_zero V).symm)))
    change x 0 • c + R (V (Fin.tail x))=0 at vanish
    rw [tail,map_zero,map_zero,add_zero] at vanish
    have head := (smul_eq_zero.mp vanish).resolve_right nc
    exact funext (Fin.cases head (congrFun tail))
  · rintro ⟨z,rfl⟩
    exact ⟨_,(projected z).symm⟩
  · rintro ⟨y,hy⟩
    have diff : x - R (V y) ∈ L.ker := by rw [LinearMap.mem_ker,map_sub,right,hy,sub_self]
    obtain ⟨t,eq⟩ := Submodule.mem_span_singleton.mp (ker ▸ diff)
    refine ⟨Fin.cons t y,?_⟩
    change Fin.cons (α:=fun _ ↦ k) t y 0 • c + R (V (Fin.tail (Fin.cons (α:=fun _ ↦ k) t y))) = x
    rw [Fin.cons_zero,Fin.tail_cons,eq,sub_add_cancel]

private theorem liftPlane_basis {R : Vec k m →ₗ[k] Vec k n} {c : Vec k n} {V : Vec k 3 →ₗ[k] Vec k m} :
    (liftPlaneCoordinates c R V) (Pi.single 0 1) = c ∧
    ∀ i, (liftPlaneCoordinates c R V) (Pi.single i.succ 1) = R (V (Pi.single i 1)) := by
  have h0 : Fin.tail (Pi.single (0 : Fin 4) 1 : Vec k 4) = 0 := by
    funext i; simp [Fin.tail,Fin.succ_ne_zero]
  have hs (i : Fin 3) : Fin.tail (Pi.single i.succ 1 : Vec k 4) = Pi.single i 1 := by
    funext j; simp [Fin.tail,Pi.single_apply]
  exact ⟨by simp [liftPlaneCoordinates,h0],fun i ↦ by simp [liftPlaneCoordinates,hs]⟩

/-- The prescribed source four-space `D` contains the projection centre.
A polynomial test nonzero on all its ordered bases remains nonzero on
the lifted frames of every plane in a nonempty target graph open. `E`
allows the source frames to be expressed in the original coordinates. -/
theorem projectionPlane_frameOpen (L : Vec k n →ₗ[k] Vec k m) (onto : Function.Surjective L)
    (one : finrank k L.ker=1) (size : 3+r=m) (D : Submodule k (Vec k n)) (rank : finrank k D=4)
    (inside : L.ker≤D) (E : Vec k n →ₗ[k] Vec k a) (F : MvPolynomial (Fin 4 × Fin a) k)
    (initial : ∀ U : Vec k 4 →ₗ[k] Vec k n, Function.Injective U → U.range = D →
      eval (secantFrameEntries fun i ↦ E (U (Pi.single i 1))) F ≠ 0) :
    ∃ (e : Fin 3 ⊕ Fin r ≃ Fin m) (A : Poly k (3*r)), A ≠ 0 ∧ ∀ W, eval W A ≠ 0 →
      ∃ U : Vec k 4 →ₗ[k] Vec k n, Function.Injective U ∧ (∀ x, x∈U.range ↔ L x∈(chartSectionMap e W).range) ∧
        eval (secantFrameEntries fun i ↦ E (U (Pi.single i 1))) F ≠ 0 := by
  classical
  obtain ⟨R,inv⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have right y : L (R y) = y := DFunLike.congr_fun inv y
  obtain ⟨c,inKer,nc⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp one.ge)
  have ker : L.ker = k ∙ c := (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem ..).mpr inKer)
    ((finrank_span_singleton nc).trans one.symm)).symm
  have add := (L.domRestrict D).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,← D.finrank_map_subtype_eq,Submodule.map_comap_subtype,
    inf_of_le_right inside,one,rank] at add
  obtain ⟨e,W₀,chart,_⟩ := subspace_frameChart size (D.map L) (by omega)
  let U (W : Vec k (3*r)) := liftPlaneCoordinates c R (chartSectionMap e W)
  have props (W) := liftPlane_range L R right c nc ker (chartSectionMap e W) (chartSectionMap_injective e W)
  have original : (U W₀).range = D := by
    have full : (D.map L).comap L=D := by rw [Submodule.comap_map_eq,sup_eq_left.mpr inside]
    ext x
    rw [(props W₀).2,← chart]
    exact SetLike.ext_iff.mp full x
  let M := containedSpaceFrame e (X : Fin (3*r) → Poly k (3*r))
  let T := E.comp R
  let vars (t : Fin 4 × Fin a) : Poly k (3*r) := Fin.cases (C (E c t.2))
    (fun i ↦ ∑ j, C (T.toMatrix' t.2 j)*M i j) t.1
  let A := aeval vars F
  have values (W : Vec k (3*r)) : eval W A = eval (secantFrameEntries fun i ↦ E ((U W) (Pi.single i 1))) F := by
    change aeval (R:=k) W (aeval vars F) = _
    rw [comp_aeval_apply,aeval_eq_eval]
    apply congrArg (fun z ↦ eval z F)
    funext ⟨i,j⟩
    change eval W (vars (i,j)) = E ((U W) (Pi.single i 1)) j
    have rows := @liftPlane_basis k _ n m R c (chartSectionMap e W)
    cases i using Fin.cases with
    | zero => simp only [vars,Fin.cases_zero,eval_C,U,rows.1]
    | succ i =>
      have model : M.map (eval W)=containedSpaceFrame e W := by
        rw [containedSpaceFrame_map]; exact congrArg _ (funext fun b ↦ eval_X (f:=W) b)
      have value (a b) : eval W (M a b) = containedSpaceFrame e W a b := congrArg (fun H ↦ H a b) model
      have basis : chartSectionMap e W (Pi.single i 1) = (containedSpaceFrame e W).row i :=
        (containedSpaceFrame_value ..).symm.trans (Matrix.single_one_vecMul ..)
      simp only [vars,Fin.cases_succ,map_sum,map_mul,eval_C,value,U,rows.2,basis]
      exact congrFun (T.toMatrix'_mulVec ((containedSpaceFrame e W).row i)) j
  have start : eval W₀ A ≠ 0 := (values W₀).trans_ne (initial _ (props W₀).1 original)
  exact ⟨e,A,fun h ↦ start (h ▸ map_zero _),fun W hw ↦ ⟨U W,(props W).1,(props W).2,(values W).symm.trans_ne hw⟩⟩

/-- A four-frame containing the given projection centre can be chosen
before making any Grassmann open requirements. -/
theorem projectionPlane_frameContainingKernel (L : Vec k n →ₗ[k] Vec k m) (onto : Function.Surjective L)
    (one : finrank k L.ker=1) (size : 3+r=m) :
    ∃ U : Vec k 4 →ₗ[k] Vec k n, Function.Injective U ∧ L.ker ≤ U.range := by
  obtain ⟨R,inv⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  obtain ⟨c,inKer,nc⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp one.ge)
  have ker : L.ker = k ∙ c := (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem ..).mpr inKer)
    ((finrank_span_singleton nc).trans one.symm)).symm
  let e : Fin 3 ⊕ Fin r ≃ Fin m := finSumFinEquiv.trans (finCongr size)
  let V := chartSectionMap (k:=k) e 0
  have lift := liftPlane_range L R (DFunLike.congr_fun inv) c nc ker V (chartSectionMap_injective e 0)
  exact ⟨_,lift.1,fun x hx ↦ (lift.2 x).mpr ((show L x=0 from hx) ▸ V.range.zero_mem)⟩

end DimensionGrowth
