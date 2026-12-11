/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.AmbientPartialElimination
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectionDegree
import TauCeti.RingTheory.MvPolynomial.Finrank
import Mathlib.Data.Nat.Choose.Bounds

/-! Clearing the denominator of the rational inverse to an inner
projection controls the bounded part of the head-degree filtration. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n d : ℕ}

def projectionTailMap (I : Ideal (Poly k (n+1))) : Poly k n →ₐ[k] (Poly k (n+1) ⧸ I) :=
  (Ideal.Quotient.mkₐ k I).comp (rename Fin.succ)

theorem hilbertFunction_ker_map_eq {R : Type} [CommRing R] [Algebra k R] (φ : Poly k n →ₐ[k] R) (t : ℕ) :
    hilbertFunction (RingHom.ker φ.toRingHom) t = finrank k ((homogeneousSubmodule (Fin n) k t).map φ.toLinearMap) := by
  let H := homogeneousSubmodule (Fin n) k t
  let I := RingHom.ker φ.toRingHom
  let f := (Ideal.Quotient.mkₐ k I).toLinearMap.domRestrict H
  let g := φ.toLinearMap.domRestrict H
  have ker : f.ker = g.ker := by
    ext x
    exact Ideal.Quotient.eq_zero_iff_mem
  have left := f.finrank_range_add_finrank_ker
  have right := g.finrank_range_add_finrank_ker
  rw [ker] at left
  have eq : finrank k f.range = finrank k g.range := by omega
  rw [show f.range=H.map (Ideal.Quotient.mkₐ k I).toLinearMap from LinearMap.range_domRestrict ..,
    show g.range=H.map φ.toLinearMap from LinearMap.range_domRestrict ..] at eq
  exact eq

theorem projectionTail_rename (g : Poly k n) : finSuccEquiv k n (rename Fin.succ g) = Polynomial.C g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp [finSuccEquiv_apply]
  | add p q hp hq => simp [hp,hq]
  | mul_X p j hp => simp [hp,finSuccEquiv_X_succ]

theorem projectionTail_headExpansion (F : Poly k (n+1)) {M : ℕ} (small : ∀ i, M < i → projectionHeadCoeff i F=0) :
    F = ∑ i ∈ Finset.range (M+1),rename Fin.succ (projectionHeadCoeff i F)*(X 0)^i := by
  let e := finSuccEquiv k n
  apply e.injective
  rw [map_sum]
  simp only [map_mul,map_pow,show e (X 0)=Polynomial.X from finSuccEquiv_X_zero,
    show ∀ f : Poly k n,e (rename Fin.succ f)=Polynomial.C f from projectionTail_rename]
  exact (e F).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr small))

/-- If x₀ A=B in the source coordinate ring and A is a nonzero linear
form of the image, multiplying by A^M embeds the bounded part of degree t
in the image piece of degree t+M. Here B is quadratic in the image coordinates. -/
theorem projectionFilteredRank_clearDenominator (I : Ideal (Poly k (n+1))) (prime : I.IsPrime)
    {A B : Poly k n} (linear : A.IsHomogeneous 1) (quad : B.IsHomogeneous 2)
    (proper : projectionTailMap I A ≠ 0)
    (inverse : Ideal.Quotient.mk I (X 0) * projectionTailMap I A = projectionTailMap I B)
    (M t : ℕ) (large : M ≤ t) : projectionFilteredRank I t M ≤
      hilbertFunction (RingHom.ker (projectionTailMap I).toRingHom) (t+M) := by
  classical
  let q := Ideal.Quotient.mkₐ k I
  let φ := projectionTailMap I
  let U := (projectionHeadSlice k n t M).map q.toLinearMap
  let V := (homogeneousSubmodule (Fin n) k (t+M)).map φ.toLinearMap
  let a := φ A
  let b := φ B
  let u := q (X 0)
  have rel : u*a=b := inverse
  have cap (z : U) : a^M * z.val ∈ V := by
    obtain ⟨F,hF,rep⟩ := z.property
    obtain ⟨hom,small⟩ := (mem_projectionHeadSlice _ _ _).mp hF
    let g (i : ℕ) := A^(M-i)*B^i*projectionHeadCoeff i F
    refine ⟨∑ i ∈ Finset.range (M+1),g i,?_,?_⟩
    · apply Submodule.sum_mem
      intro i hi
      have le : i≤M := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have form := ((linear.pow (M-i)).mul (quad.pow i)).mul
        (hom.finSuccEquiv_coeff_isHomogeneous i (t-i) (by omega))
      exact (show 1*(M-i)+2*i+(t-i)=t+M by omega) ▸ form
    · have expand := congrArg q (projectionTail_headExpansion F (fun j hj ↦ small j hj.le))
      simp only [map_sum,map_mul,map_pow] at expand
      change φ (∑ i ∈ Finset.range (M+1),g i) = a^M * z.val
      rw [←rep,show q.toLinearMap F=q F from rfl,expand,Finset.mul_sum,map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have le : i≤M := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      change φ (A^(M-i)*B^i*projectionHeadCoeff i F) = a^M*(φ (projectionHeadCoeff i F)*u^i)
      simp only [map_mul,map_pow]
      change a^(M-i)*b^i*_ = _
      rw [←rel,mul_pow]
      calc
        _ = (a^(M-i)*a^i)*(φ (projectionHeadCoeff i F)*u^i) := by ring
        _ = _ := by rw [←pow_add,Nat.sub_add_cancel le]
  let L : U →ₗ[k] V := ((LinearMap.mulLeft k (a^M)).comp U.subtype).codRestrict V cap
  have inject : Function.Injective L := fun _ _ eq ↦ Subtype.ext
    (mul_left_cancel₀ (pow_ne_zero M proper) (congrArg (fun v : V ↦ v.val) eq))
  rw [hilbertFunction_ker_map_eq]
  exact LinearMap.finrank_le_finrank_of_injective inject

/-- Comparing leading coefficients when the error is bounded by the
Hilbert function of a projective d-space gives degree loss at most one. -/
theorem degree_le_shiftedHilbert_add_projectiveSpace {m a b M : ℕ}
    {I : Ideal (Poly k n)} {J : Ideal (Poly k m)} (source : DimDegree I d a) (image : DimDegree J d b)
    (bound : ∀ t, M ≤ t → hilbertFunction I t ≤ hilbertFunction J (t+M)+(t+d).choose d) : a ≤ b+1 := by
  obtain ⟨P,_,dp,lp,T,pt⟩ := source
  obtain ⟨Q,_,dq,lq,U,qt⟩ := image
  let R := Q.comp (Polynomial.X + Polynomial.C (M:ℚ))
  let B := (Polynomial.X + Polynomial.C (d:ℚ))^d
  let E := Polynomial.C (d.factorial:ℚ)*(P-R)-B
  have dr : R.natDegree=d := by
    simp only [R,Polynomial.natDegree_comp,Polynomial.natDegree_X_add_C,mul_one,dq]
  have lr : R.leadingCoeff=Q.leadingCoeff := by
    dsimp only [R]
    rw [Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_X_add_C]; decide),
      (Polynomial.monic_X_add_C (M:ℚ)).leadingCoeff,one_pow,mul_one]
  have db : B.natDegree=d := by simp only [B,Polynomial.natDegree_pow,Polynomial.natDegree_X_add_C,mul_one]
  have lb : B.leadingCoeff=1 := ((Polynomial.monic_X_add_C (d:ℚ)).pow d).leadingCoeff
  have upper : E.natDegree ≤ d := by
    apply (Polynomial.natDegree_sub_le ..).trans (max_le _ db.le)
    exact (Polynomial.natDegree_mul_le ..).trans (by
      rw [Polynomial.natDegree_C,zero_add]
      exact (Polynomial.natDegree_sub_le ..).trans (max_le dp.le dr.le))
  by_contra! bad
  have coeff : 0 < E.coeff d := by
    have p : P.coeff d=P.leadingCoeff := by rw [←dp]; rfl
    have r : R.coeff d=Q.leadingCoeff := by rw [←lr,←dr]; rfl
    have z : B.coeff d=1 := by rw [←db]; exact lb
    simp only [E,Polynomial.coeff_sub,Polynomial.coeff_C_mul,p,r,z,mul_sub]
    rw [mul_comm _ P.leadingCoeff,lp,mul_comm _ Q.leadingCoeff,lq]
    have gt : (b:ℚ)+1<a := by exact_mod_cast bad
    linarith
  have pos : 0<E.leadingCoeff := by
    rwa [Polynomial.leadingCoeff,Polynomial.natDegree_eq_of_le_of_coeff_ne_zero upper coeff.ne']
  obtain ⟨t,ht,hpos⟩ := ((Filter.eventually_ge_atTop (max M (max T U))).and (eventually_pos_eval_nat _ pos)).exists
  have all := (Nat.cast_le (α:=ℚ)).mpr (bound t (le_trans (le_max_left ..) ht))
  push_cast at all
  have fac : (0:ℚ)<d.factorial := by exact_mod_cast d.factorial_pos
  have chooseBound := (le_div_iff₀ fac).mp (Nat.choose_le_pow_div (α:=ℚ) d (t+d))
  have low : (hilbertFunction I t:ℚ)-hilbertFunction J (t+M) ≤ (t+d).choose d := by linarith only [all]
  have cmp := (mul_le_mul_of_nonneg_right low fac.le).trans chooseBound
  have val : R.eval (t:ℚ)=hilbertFunction J (t+M) := by
    rw [show R=_ from rfl,Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,
      ←Nat.cast_add,qt]
    omega
  simp only [E,B,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,
    Polynomial.eval_add,Polynomial.eval_X,pt t (by omega),val] at hpos
  push_cast at cmp
  linarith only [hpos,cmp]

end DimensionGrowth
