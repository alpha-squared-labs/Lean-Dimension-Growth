/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightScaleRatio
import DimensionGrowth.Proofs.EtaleCohomology.Curves.Coverings.DenominatorPoles
import Mathlib.Tactic

/-! Endpoint deletions on a free-scale ray in the moving-pencil count in eight effective
variables. In the basis given by the singular direction `q` and the transverse displacement `p`,
the dehomogenized endpoint polynomial is `(H * det M)(p + z*q)`. -/

public noncomputable section
open Polynomial Finset
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k] [Fintype k]

/-- Both endpoint directions and both original scalar coordinates are tested.
Here `b` and `v` are the parallel components on the ray, and `w` is the
scalar displacement. -/
@[expose] def movingEightScaleEndpoints (J : k[X]) (U b v w r x : k) : Prop :=
  let σ := U/(r*(1-r))
  let ξ := -x*b - v/(σ*x)
  J.eval (-x/r) ≠ 0 ∧ J.eval (x/(1-r)) ≠ 0 ∧ ξ-r*w ≠ 0 ∧ ξ+(1-r)*w ≠ 0

omit [Fintype k] in
/-- If both scalar endpoints vanish identically, the actual masked sum is zero. -/
theorem movingEight_scaleEndpoints_empty (J : k[X]) (U r x : k) :
    ¬ movingEightScaleEndpoints J U 0 0 0 r x := by simp [movingEightScaleEndpoints]

/-- For a nonempty scalar-endpoint family the two denominator ratios,
two proper direction sections of degree `deg J`, and the two scalar
quadratics remove at most `2*deg J + 6` ratios for every fixed `s ≠ 0`. -/
theorem movingEight_scaleEndpoints_card (J : k[X]) (nonzero : J ≠ 0)
    (U b v w : k) (unit : U ≠ 0) (live : b ≠ 0 ∨ w ≠ 0 ∨ v ≠ 0) (s : k) (ns : s ≠ 0) :
    (movingScaleExcluded U (movingEightScaleEndpoints J U b v w) s).card ≤ 2*J.natDegree+6 := by
  classical
  let z := s/U
  have nz : z ≠ 0 := div_ne_zero ns unit
  let L (e : k) : k[X] := C z*X+C e
  let Z (e : k) : k[X] := C (b*z)*X^2 + C (-b*z-w)*X + C (-v/s+e)
  have dL (e : k) : (L e).natDegree=1 := by dsimp [L]; compute_degree; grind
  have jL (e : k) : J.comp (L e) ≠ 0 := by
    intro zero
    obtain h | h := comp_eq_zero_iff.mp zero
    · exact nonzero h
    · have deg := congrArg natDegree h.2
      simp only [dL,natDegree_C] at deg
      omega
  have dZ (e : k) : (Z e).natDegree ≤ 2 := by dsimp [Z]; compute_degree
  have noZ (e : k) (he : e=0 ∨ e=w) : Z e ≠ 0 := by
    intro zero
    have hi := congrArg (fun P : k[X] ↦ P.coeff 2) zero
    norm_num only [Z,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X,coeff_C,coeff_zero] at hi
    have hb : b=0 := by simpa [nz] using hi
    have mid := congrArg (fun P : k[X] ↦ P.coeff 1) zero
    simp [Z,hb] at mid
    have ew : e=0 := he.elim id (fun eq ↦ eq.trans mid)
    have low := congrArg (fun P : k[X] ↦ P.coeff 0) zero
    simp [Z,hb,mid,ew,ns] at low
    exact (by simpa [hb,mid] using live : v ≠ 0) low
  let P : k[X] := X*(X-1)*J.comp (L (-z))*J.comp (L 0)*Z 0*Z w
  have nx : (X-1 : k[X]) ≠ 0 := X_sub_C_ne_zero 1
  have np : P ≠ 0 := by dsimp only [P]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero X_ne_zero nx) (jL _)) (jL _)) (noZ _ (Or.inl rfl))) (noZ _ (Or.inr rfl))
  have degP : P.natDegree ≤ 2*J.natDegree+6 := by
    dsimp only [P]
    calc
      _ ≤ (X:k[X]).natDegree + (X-1 : k[X]).natDegree + (J.comp (L (-z))).natDegree +
          (J.comp (L 0)).natDegree + (Z 0).natDegree + (Z w).natDegree := by compute_degree; simp [show (X-1 : k[X]).natDegree=1 by simpa using natDegree_X_sub_C (1:k)]
      _ ≤ _ := by simp only [natDegree_X,natDegree_comp,dL,mul_one,show (X-1 : k[X]).natDegree=1 by simpa using natDegree_X_sub_C (1:k)]; have := dZ 0; have := dZ w; omega
  apply (card_le_card (t:=P.roots.toFinset) ?_).trans ((Multiset.toFinset_card_le _).trans (P.card_roots'.trans degP))
  intro r bad
  apply Multiset.mem_toFinset.mpr
  apply (mem_roots np).mpr
  by_contra notRoot
  let x := s*(r*(1-r))/U
  have val : P.eval r = r*(r-1)*J.eval (z*r-z)*J.eval (z*r)*(Z 0).eval r*(Z w).eval r := by
    simp [P,L,Polynomial.eval_comp,sub_eq_add_neg]
  have pr : P.eval r ≠ 0 := notRoot
  rw [val] at pr
  simp only [mul_ne_zero_iff] at pr
  obtain ⟨⟨⟨⟨⟨nr,nr1⟩,left⟩,right⟩,first⟩,last⟩ := pr
  have one : r ≠ 1 := sub_ne_zero.mp nr1
  have diff := sub_ne_zero.mpr one.symm
  have image : x = z*(r*(1-r)) := by dsimp [x,z]; ring
  have scaled : U/(r*(1-r))*x=s := by dsimp [x]; field_simp [nr,diff]
  have slope1 : -x/r=z*r-z := by rw [image]; field_simp [nr]; ring
  have slope2 : x/(1-r)=z*r := by rw [image]; field_simp [diff]
  have xi (e : k) : (Z e).eval r = -x*b-v/s-r*w+e := by simp [Z,image]; ring
  apply (mem_filter.mp bad).2
  refine ⟨nr,one,?_⟩
  change movingEightScaleEndpoints J U b v w r x
  dsimp only [movingEightScaleEndpoints]
  rw [scaled,slope1,slope2]
  exact ⟨left,right,by simpa only [xi,add_zero] using first,
    by simpa only [xi,show -x*b - v/s-r*w+w = -x*b - v/s+(1-r)*w by ring] using last⟩

/-- The true homogeneous normal tests, in the ordered transverse basis
`(q,p)`. The two input quadratics are `H` and the determinant of the
binary pencil, with their coefficients in this basis. -/
@[expose] def movingEightRayEndpoints (H D : Poly k 2) (U b v w r x : k) : Prop :=
  let σ := U/(r*(1-r))
  let ξ := -x*b-v/(σ*x)
  MvPolynomial.eval ![x,-r] (H*D) ≠ 0 ∧ MvPolynomial.eval ![x,1-r] (H*D) ≠ 0 ∧
    ξ-r*w ≠ 0 ∧ ξ+(1-r)*w ≠ 0

/-- In odd characteristic, the complete masked free-scale row on a singular
direction saves a square root unless the even-rank phase is identically
zero. The `14` includes both forbidden scalar ratios. -/
theorem movingEight_singularScaleRows (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2)
    (H D : Poly k 2) (hH : H.IsHomogeneous 2) (hD : D.IsHomogeneous 2) (nH : H ≠ 0) (nD : D ≠ 0)
    (U b v w c a d l : k) (unit : U ≠ 0) (R : ℕ) :
    let S := movingEightScalePairSum ψ U c a d l (fun s ↦ (quadraticChar k s : ℂ)^R)
      (movingEightRayEndpoints H D U b v w)
    (c ≠ 0 ∨ a ≠ 0 ∨ l ≠ 0 ∨ d ≠ 0 ∨ Odd R → ‖S‖ ≤ residueSize k*(14+3*Real.sqrt (residueSize k))) ∧
    (b ≠ 0 ∨ w ≠ 0 ∨ v ≠ 0 → c=0 → a=0 → l=0 → d=0 → Even R →
      ‖S-(Fintype.card k:ℂ)*(Fintype.card k-1)‖ ≤ residueSize k*14) := by
  classical
  intro S
  by_cases live : b ≠ 0 ∨ w ≠ 0 ∨ v ≠ 0
  swap
  · push Not at live
    obtain ⟨rfl,rfl,rfl⟩ := live
    have empty : S=0 := by simp [S,movingEightScalePairSum,movingEightRayEndpoints]
    constructor
    · intro _
      rw [empty,norm_zero]
      dsimp only [residueSize]
      positivity
    · simp
  obtain ⟨J,degree,form,_⟩ := binaryForm_univariate (H*D) (hH.mul hD)
  have nz : J ≠ 0 := by
    rintro rfl
    exact mul_ne_zero nH nD (by simpa using form.symm)
  have mask (s : k) (ns : s ≠ 0) :
      (movingScaleExcluded U (movingEightRayEndpoints H D U b v w) s).card ≤ 14 := by
    have equal : movingScaleExcluded U (movingEightRayEndpoints H D U b v w) s =
        movingScaleExcluded U (movingEightScaleEndpoints J U b v w) s := by
      ext r
      simp only [movingScaleExcluded,mem_filter,mem_univ,true_and]
      apply not_congr
      apply and_congr_right
      intro nr
      apply and_congr_right
      intro one
      let x := s*(r*(1-r))/U
      have low : (![x,-r] : Vec k 2) 1 ≠ 0 := neg_ne_zero.mpr nr
      have high : (![x,1-r] : Vec k 2) 1 ≠ 0 := sub_ne_zero.mpr one.symm
      change movingEightRayEndpoints H D U b v w r x ↔ movingEightScaleEndpoints J U b v w r x
      simp only [movingEightRayEndpoints,movingEightScaleEndpoints,←form,Polynomial.eval_homogenize degree _ low,
        Polynomial.eval_homogenize degree _ high,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,
        div_neg,neg_div,mul_ne_zero_iff]
      exact ⟨fun ⟨h,j,same⟩ ↦ ⟨h.1,j.1,same⟩,fun ⟨h,j,same⟩ ↦
        ⟨⟨h,pow_ne_zero _ (neg_ne_zero.mpr nr)⟩,⟨j,pow_ne_zero _ (sub_ne_zero.mpr one.symm)⟩,same⟩⟩
    rw [equal]
    exact (movingEight_scaleEndpoints_card J nz U b v w unit live s ns).trans (by omega)
  have rows := movingEight_scaleRatioRows ψ nt odd U c a d l unit R _ 14 mask
  exact ⟨rows.1,fun _ ↦ rows.2⟩

end DimensionGrowth
