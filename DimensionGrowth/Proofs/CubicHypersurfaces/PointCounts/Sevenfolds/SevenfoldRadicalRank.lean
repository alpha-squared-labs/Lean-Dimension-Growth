/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.IndependentRadicalPolars
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricSectionHessianRank
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectiveChartDegree
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fourfolds.FourfoldSpaceIncidence
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.VertexDisplacements
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.Algebra.MvPolynomial.Degrees

/-! Restriction of a low Hessian rank to a quadric flag on a cubic
sevenfold. Minors of order at most two of the radical columns have
degree below three. Rank bounds on those columns therefore extend
from the cubic off the normal hyperplane to the entire affine space. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] {n r s : ℕ}

/-- A polynomial of smaller degree vanishing on an integral
hypersurface off a proper linear subspace is identically zero. -/
theorem lowerDegree_eq_zero_on_cubicOpen {F : Poly k n} (hom : F.IsHomogeneous 3) (irr : Irreducible F)
    (H : Submodule k (Vec k n)) (proper : H≠⊤) (P : Poly k n) (deg : P.totalDegree<3)
    (van : ∀ x,eval x F=0 → x∉H → eval x P=0) : P=0 := by
  obtain ⟨L,lin,nz,out⟩ := linearForm_on_proper_subspace H proper
  let I := Ideal.span {F}
  have prime : I.IsPrime := (Ideal.span_singleton_prime irr.ne_zero).mpr irr.prime
  have nL : L∉I := by
    intro mem
    have le := totalDegree_le_of_dvd_of_isDomain (Ideal.mem_span_singleton.mp mem) nz
    rw [hom.totalDegree irr.ne_zero,lin.totalDegree nz] at le
    omega
  let U := {x : Vec k n | eval x F=0 ∧ x∉H}
  have inc := vanishingIdeal_le_prime_of_open I prime L nL U (fun x hx avoid ↦
    ⟨hx F (Ideal.mem_span_singleton_self F),fun inside ↦ avoid (out _ inside)⟩)
  have divides := Ideal.mem_span_singleton.mp (inc (show P∈vanishingIdeal k U from fun x hx ↦ van x hx.1 hx.2))
  by_contra ne
  have le := totalDegree_le_of_dvd_of_isDomain divides ne
  rw [hom.totalDegree irr.ne_zero] at le
  omega

private theorem linearMatrix_lowRank_on_cubicOpen {F : Poly k n} (hom : F.IsHomogeneous 3) (irr : Irreducible F)
    (H : Submodule k (Vec k n)) (proper : H≠⊤) (M : Matrix (Fin r) (Fin s) (Poly k n))
    (linear : ∀ i j,(M i j).totalDegree≤1) {c : ℕ} (small : c≤1)
    (low : ∀ x,eval x F=0 → x∉H → (M.map (eval x)).rank≤c) (y : Vec k n) : (M.map (eval y)).rank≤c := by
  by_contra! high
  obtain ⟨a,b,minor⟩ := (flagFrame_rank_iff_minor (M.map (eval y)) (c+1)).mp high
  let D := (M.submatrix a b).det
  have deg := totalDegree_det_le (d:=1) (M:=M.submatrix a b) (fun i j ↦ linear (a i) (b j))
  simp only [Fintype.card_fin,mul_one] at deg
  have zero : D=0 := lowerDegree_eq_zero_on_cubicOpen hom irr H proper D
    (deg.trans_lt (by omega)) (fun x hx off ↦ by
      rw [show D=(M.submatrix a b).det from rfl,(eval x).map_det_submatrix]
      by_contra nz
      exact (Nat.not_succ_le_self c) (((flagFrame_rank_iff_minor (M.map (eval x)) _).mpr ⟨a,b,nz⟩).trans (low x hx off)))
  exact minor (by rw [←(eval y).map_det_submatrix,show (M.submatrix a b).det=0 from zero,map_zero])

private theorem hessianColumns_lowRank_on_cubicOpen [CharZero k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    (irr : Irreducible F) (H A : Submodule k (Vec k n)) (proper : H≠⊤) {c : ℕ} (small : c≤1)
    (low : ∀ x,eval x F=0 → x∉H → finrank k (A.map (hessian F x).mulVecLin)≤c) (y : Vec k n) :
    finrank k (A.map (hessian F y).mulVecLin)≤c := by
  let e := (finBasis k A).equivFun.symm
  let U := A.subtype.comp e.toLinearMap
  have range : U.range=A := by rw [show U=_ from rfl,LinearMap.range_comp_of_range_eq_top _ e.range,A.range_subtype]
  let P : Mat (Poly k n) n := fun i j ↦ pderiv i (pderiv j F)
  let M := P*U.toMatrix'.map C
  have linear (i j) : (M i j).totalDegree≤1 := by
    apply (totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
    intro l _
    have lin : (P i l).IsHomogeneous 1 := hom.pderiv.pderiv
    exact (totalDegree_mul ..).trans (by simpa only [Matrix.map_apply,totalDegree_C,add_zero] using lin.totalDegree_le)
  have rk (x : Vec k n) : (M.map (eval x)).rank=finrank k (A.map (hessian F x).mulVecLin) := by
    have mat : M.map (eval x) = hessian F x*U.toMatrix' := by
      rw [show M=_ from rfl,Matrix.map_mul]
      have c : (U.toMatrix'.map (C : k →+* Poly k n)).map (eval x)=U.toMatrix' := by
        ext i j
        exact eval_C ..
      rw [c]
      rfl
    rw [mat,
      ←Matrix.finrank_range_mulVecLin,Matrix.mulVecLin_mul,LinearMap.range_comp]
    rw [show U.toMatrix'.mulVecLin=U from LinearMap.ext (LinearMap.toMatrix'_mulVec U),range]
  rw [←rk y]
  exact linearMatrix_lowRank_on_cubicOpen hom irr H proper M linear small (fun x hx off ↦ rk x ▸ low x hx off) y

/-- A codimension-two quadric flag in nine variables with at least
eight effective coordinates and Hessian rank at most six on the
cubic can only have transverse rank six. Its one-dimensional radical
is then the full vector vertex. -/
theorem sevenfold_quadricFlag_onlyRankSix [CharZero k] {F : Poly k 9} (hom : F.IsHomogeneous 3)
    (irr : Irreducible F) {A S H : Submodule k (Vec k 9)} {R : ℕ} (flag : normalFlag F A S H R)
    (codim : finrank k S+2=9) (large : 3≤R) (eff : 8≤effective F)
    (rankOn : ∀ x,eval x F=0 → (hessian F x).rank≤6) :
    R=6 ∧ effective F=8 ∧ finrank k A=1 ∧ A=(cubicHessianMap F).ker := by
  have hyp := flag.2.2.1
  have proper : H≠⊤ := by rintro rfl; rw [finrank_top,finrank_fin_fun] at hyp; omega
  have law (x) (hx : eval x F=0) (off : x∉H) : R+2*finrank k (A.map (hessian F x).mulVecLin)≤6 :=
    (normalFlag_offHessian_rank hom flag x off).trans (rankOn x hx)
  have all (c : ℕ) (low : c≤1) (budget : 6<R+2*(c+1)) (y : Vec k 9) :
      finrank k (A.map (hessian F y).mulVecLin)≤c :=
    hessianColumns_lowRank_on_cubicOpen hom irr H A proper low (fun x hx off ↦ by have := law x hx off; omega) y
  have rad : finrank k A+R=finrank k S := by obtain ⟨_,_,_,_,_,_,_,_,_,_,h⟩ := flag; exact h
  have five : 5≤R := by
    by_contra! small
    obtain ⟨x,_,pair,_⟩ := normalFlag_twoActiveHessian hom flag (by omega)
    have one := all 1 le_rfl (by omega) x
    omega
  let V := (cubicHessianMap F).ker
  have sub : A≤V := by
    intro u hu
    change cubicHessianMap F u=0
    rw [cubicHessianMap_apply hom]
    ext i j
    let v : Vec k 9 := Pi.single j 1
    have zero := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero (all 0 (by decide) (by omega) v))
    have hit : (hessian F v).mulVecLin u∈A.map (hessian F v).mulVecLin := Submodule.mem_map_of_mem hu
    have dead : hessian F v *ᵥ u=0 := (Submodule.mem_bot k).mp (zero ▸ hit)
    rw [cubicHessian_mul_swap hom] at dead
    simpa [v] using congrFun dead i
  have vr : effective F+finrank k V=9 := by
    rw [show V=(cubicHessianMap F).ker from rfl,cubicHessianMap_ker hom]
    exact (vertex_kernel_rank F).2
  have spans := irreducibleHypersurface_span_outside hom irr (by decide) H proper
  obtain ⟨x,hx,off⟩ : ∃ x : Vec k 9,eval x F=0 ∧ x∉H := by
    by_contra! no
    exact proper (top_unique (spans ▸ (Submodule.span_le.mpr (fun y hy ↦ no y hy.1))))
  have six := law x hx off
  have dims := Submodule.finrank_mono sub
  refine ⟨by omega,by omega,by omega,?_⟩
  change A=V
  exact Submodule.eq_of_le_of_finrank_le sub (by omega)

end DimensionGrowth
