/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalDegreeQuadricLocus
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.PrimeConeJacobianRank
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.TernaryPolarPencil
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionPolars
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.TangentCubicPlanes
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! The exceptional linear space of an inner projection is the image
of the tangent space at the centre. Its containment in the projected
variety is proved by differentiating a Jacobian minor. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] {n c d : ℕ}

private theorem polar_det_at_zero_row_column (A : Mat (Poly k n) (c+1)) (p v : Vec k n)
    (row : ∀ j,eval p (A 0 j)=0) (col : ∀ i,eval p (A i 0)=0) :
    eval p (polar A.det v)=eval p (polar (A 0 0) v)*eval p (A.submatrix Fin.succ Fin.succ).det := by
  let D : Derivation k (Poly k n) (Poly k n) := ∑ i,v i • pderiv i
  have diff (F : Poly k n) : D F=polar F v := by simp [D,polar]
  let N (i : Fin (c+1)) := (A.submatrix i.succAbove Fin.succ).det
  have minors (i : Fin c) : eval p (N i.succ)=0 := by
    let : NeZero c := ⟨by have := i.isLt;omega⟩
    rw [show N i.succ=(A.submatrix i.succ.succAbove Fin.succ).det from rfl,(eval p).map_det]
    exact det_eq_zero_of_row_eq_zero 0 (fun j ↦ by
      change eval p (A (i.succ.succAbove 0) j.succ)=0
      simpa using row j.succ)
  have term (i : Fin (c+1)) :
      eval p (D ((-1)^i.val*A i 0*N i))=(-1)^i.val*eval p (D (A i 0))*eval p (N i) := by
    simp [Derivation.leibniz,col,mul_comm]
  rw [←diff A.det,Matrix.det_succ_column_zero,map_sum,map_sum]
  calc
    _ = ∑ i : Fin (c+1),(-1)^i.val*eval p (D (A i 0))*eval p (N i) :=
      Finset.sum_congr rfl fun i _ ↦ term i
    _ = _ := by rw [Fin.sum_univ_succ];simp only [minors,mul_zero,Finset.sum_const_zero,add_zero,Fin.val_zero,pow_zero,one_mul,diff];simp [N]


private theorem tangent_quadric_minor [PerfectField k] [CharZero k] {S : Set (Vec k n)}
    (prime : (vanishingIdeal k S).IsPrime) (dim : affineDim S=d) (size : d+c=n)
    (p : Vec k n) (P : Fin c → Poly k n) (van : ∀ i,P i∈vanishingIdeal k S)
    (j : Fin c → Fin n) (regular : ((jacobian P p).submatrix id j).det≠0)
    (q : coneQuadrics S) (sing : gradientAt q.val p=0)
    (v : Vec k n) (tangent : v∈curveConeTangent (vanishingIdeal k S) p) : eval v q.val=0 := by
  let Q : Fin (c+1) → Poly k n := Fin.cons q.val P
  let A : Mat (Poly k n) (c+1) := fun i ↦ Fin.cons (polar (Q i) v) (fun a ↦ pderiv (j a) (Q i))
  let V : Matrix (Fin n) (Fin (c+1)) k := fun i ↦ Fin.cons (v i) (fun a ↦ (Pi.single (j a) 1 : Vec k n) i)
  have eq (x : Vec k n) : A.map (eval x)=jacobian Q x*V := by
    ext i a
    cases a using Fin.cases with
    | zero =>
      change eval x (polar (Q i) v)=∑ b,eval x (pderiv b (Q i))*v b
      simp [polar,smul_eq_C_mul,mul_comm]
    | succ a =>
      change eval x (pderiv (j a) (Q i))=∑ b,eval x (pderiv b (Q i))*(Pi.single (j a) 1 : Vec k n) b
      simp [Pi.single_apply]
  have inside (i) : Q i∈vanishingIdeal k S := Fin.cases q.property.2 van i
  have member : A.det∈vanishingIdeal k S := by
    intro x hx
    rw [aeval_eq_eval,(eval x).map_det]
    change (A.map (eval x)).det=0
    rw [eq]
    by_contra unit
    have rank := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr unit))
    have upper := jacobian_rank_on_primeSet S prime dim Q inside x hx
    have le := Matrix.rank_mul_le_left (jacobian Q x) V
    rw [rank,Fintype.card_fin] at le
    omega
  have col (i) : eval p (A i 0)=0 := (mem_curveConeTangent ..).mp tangent _ (inside i)
  have row (a) : eval p (A 0 a)=0 := Fin.cases (col 0) (fun h ↦ congrFun sing (j h)) a
  have zero := (mem_curveConeTangent ..).mp tangent _ member
  rw [polar_det_at_zero_row_column A p v row col] at zero
  have minor : eval p (A.submatrix Fin.succ Fin.succ).det≠0 := by
    rw [(eval p).map_det]
    exact regular
  have twice := (mul_eq_zero.mp zero).resolve_right minor
  obtain ⟨sym,grad,diag⟩ := quadricHessian_spec (show q.val.IsHomogeneous 2 from q.property.1)
  -- The diagonal second derivative of a homogeneous quadric is twice its value.
  have lin : polar q.val v=linForm ((quadricHessian k n q.val) *ᵥ v) := by
    apply MvPolynomial.funext
    intro z
    rw [eval_polar_eq_dot_gradient]
    have gr : gradientAt q.val z=(quadricHessian k n q.val) *ᵥ z := by
      funext a
      change eval z (pderiv a q.val)=_
      rw [grad];simp [linForm,mulVec,dotProduct]
    rw [gr]
    change v ⬝ᵥ _=_
    rw [sym.dotProduct_mulVec_comm]
    simp [linForm,dotProduct,mul_comm]
  change eval p (polar (polar q.val v) v)=0 at twice
  rw [lin,eval_polar_eq_dot_gradient] at twice
  have g : gradientAt (linForm ((quadricHessian k n q.val) *ᵥ v)) p=(quadricHessian k n q.val) *ᵥ v := by
    funext a;change eval p (pderiv a (linForm _))=_;rw [pderiv_linForm,eval_C]
  rw [g] at twice
  exact (mul_eq_zero.mp ((diag v).symm.trans twice)).resolve_left (by norm_num)

/-- A quadric singular at a regular point of an integral affine set
vanishes on its entire embedded tangent space at that point. -/
theorem regularPoint_singularQuadric_tangent [CharZero k] {S : Set (Vec k n)}
    (prime : (vanishingIdeal k S).IsPrime) (dim : affineDim S=d)
    (p : Vec k n) (regular : finrank k (curveConeTangent (vanishingIdeal k S) p)=d)
    (q : coneQuadrics S) (sing : gradientAt q.val p=0)
    (v : Vec k n) (tangent : v∈curveConeTangent (vanishingIdeal k S) p) : eval v q.val=0 := by
  classical
  let I := vanishingIdeal k S
  let rows := (fun F : Poly k n ↦ gradientAt F p) '' (I : Set (Poly k n))
  let U := Submodule.span k rows
  obtain ⟨b,inside,span,_⟩ := Submodule.exists_fun_fin_finrank_span_eq k rows
  choose P mem row using inside
  let J := jacobian P p
  have eqRows : J.row=b := funext row
  have size : d+finrank k U=n := by
    rw [←regular,curveConeTangent_eq_gradientAnnihilator,add_comm]
    exact coordinateAnnihilator_rank U
  have rank : J.rank=finrank k U := by rw [←J.finrank_span_range_row,eqRows,span]
  obtain ⟨a,j,nz⟩ := (flagFrame_rank_iff_minor J _).mp rank.ge
  exact tangent_quadric_minor prime dim size p (fun i ↦ P (a i)) (fun i ↦ mem (a i)) j nz q sing v tangent

/-- Projection from a nonvertex point of a variety of minimal degree
contains the projection of the entire tangent space in its closed image.
The exceptional projective linear space has dimension d−1. -/
theorem minimalDegree_projectFrom_tangent [IsAlgClosed k] [CharZero k]
    {S : Set (Vec k (n+1))} (closed : closedCone S) (prime : (vanishingIdeal k S).IsPrime)
    (span : Submodule.span k S=⊤) (degree : coneDegree S d (c+2)) (ambient : d+c+1=n)
    (p : Vec k (n+1)) (on : p∈S) (nonvertex : ∃ x∈S,∃ a : k,x+a • p∉S) :
    ∃ T : Vec k (n+1) →ₗ[k] Vec k n,Function.Surjective T ∧ T.ker=k ∙ p ∧
      let Z := zeroLocus k (vanishingIdeal k (T '' S))
      let W := (curveConeTangent (vanishingIdeal k S) p).map T
      closedCone Z ∧ (vanishingIdeal k Z).IsPrime ∧ Submodule.span k Z=⊤ ∧ coneDegree Z d (c+1) ∧
        finrank k W=d ∧ (W : Set (Vec k n))⊆Z := by
  obtain ⟨T,onto,ker,cl,pr,sp,deg⟩ := minimalDegree_projectFrom closed prime span degree
    (by omega) (by omega) p on nonvertex
  let U := curveConeTangent (vanishingIdeal k S) p
  have smooth : finrank k U=d+1 := minimalDegree_nonvertex_tangent closed prime span degree
    (by omega) (by omega) on nonvertex
  have contains : T.ker≤U := ker ▸ (Submodule.span_singleton_le_iff_mem ..).mpr
    (conePoint_mem_tangent closed.2 on)
  have tp : T p=0 := LinearMap.mem_ker.mp (ker ▸ Submodule.mem_span_singleton_self p)
  have np : p≠0 := by
    rintro rfl
    obtain ⟨x,hx,a,out⟩ := nonvertex
    simp [hx] at out
  have dim : affineDim S=↑(d+1) := coneDimension_of_dimDegree _ (spanningCone_projectiveIdeal closed prime span (by omega)) degree
  refine ⟨T,onto,ker,cl,pr,sp,deg,?_,?_⟩
  · let R := T.comp U.subtype
    have h := R.finrank_range_add_finrank_ker
    have image : R.range=U.map T := by rw [show R=T.comp U.subtype from rfl,LinearMap.range_comp,Submodule.range_subtype]
    have kernel : R.ker.map U.subtype=T.ker := by
      rw [show R=T.comp U.subtype from rfl,LinearMap.ker_comp,Submodule.map_comap_subtype,inf_eq_right.mpr contains]
    have one : finrank k R.ker=1 := by
      rw [←Submodule.finrank_map_subtype_eq U R.ker,kernel,ker,finrank_span_singleton np]
    rw [image,one,smooth] at h
    exact Nat.add_right_cancel h
  · rintro _ ⟨v,hv,rfl⟩
    apply (minimalDegree_quadricLocus cl pr sp deg (by omega) (T v)).mpr
    intro r
    have member : linearPullback T r.val∈coneQuadrics S := by
      refine ⟨homogeneous_linearPullback _ r.property.1,?_⟩
      intro x hx
      exact (eval_linearPullback ..).trans (r.property.2 _ ((zeroLocus_vanishingIdeal_le _) ⟨x,hx,rfl⟩))
    have sing : gradientAt (linearPullback T r.val) p=0 := by
      funext i
      rw [gradientAt_linearPullback,tp]
      apply Finset.sum_eq_zero
      intro j _
      have hom : (pderiv j r.val).IsHomogeneous 1 := (show r.val.IsHomogeneous 2 from r.property.1).pderiv
      have zero : gradientAt r.val 0 j=0 := by
        change eval 0 (pderiv j r.val)=0
        rw [eval_zero]
        exact hom.coeff_eq_zero (d:=0) (by simp)
      rw [zero,zero_mul]
    exact (eval_linearPullback T v r.val).symm.trans
      (regularPoint_singularQuadric_tangent prime dim p smooth ⟨_,member⟩ sing v hv)

end DimensionGrowth
