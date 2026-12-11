/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiArtinHasseOrbit
import all DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiArtinHasseLog
import Mathlib.Tactic

/-! Two integral formal exponentials with proportional logarithms. If the
first exponential starts with 1+X, its m-th power minus one divides that
of the second in the integral coefficient ring. -/
@[expose] public noncomputable section
open PowerSeries
namespace DimensionGrowth.BettiPhaseGraph

variable {K R : Type} [Field K] [CharZero K] [CommRing R]

private theorem formalExp_inj {A B : PowerSeries K} (a : constantCoeff A=0)
    (b : constantCoeff B=0) (eqn : formalExp A=formalExp B) : A=B := by
  have der := congrArg (derivative (R:=K)) eqn
  rw [formalExp_derivative _ a,formalExp_derivative _ b,←eqn] at der
  have nz : formalExp A≠0 := fun h ↦ by simpa [h] using formalExp_constant _ a
  have same := mul_left_cancel₀ nz der
  ext n
  cases n with
  | zero => simp only [coeff_zero_eq_constantCoeff,a,b]
  | succ n =>
    have h := congrArg (coeff n) same
    rw [coeff_derivative,coeff_derivative] at h
    exact mul_right_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n) h

omit [CharZero K] in
private theorem mapped_const_zero (h : R →+* K) {a : PowerSeries R} (z : constantCoeff a=0) :
    constantCoeff (a.map h)=0 := by
  rw [←coeff_zero_eq_constantCoeff_apply,coeff_map,coeff_zero_eq_constantCoeff,z,map_zero]

private theorem subst_dvd (A B : PowerSeries R) (a : constantCoeff A=0) (b : constantCoeff B=0) :
    A ∣ subst A B := by
  obtain ⟨Q,h⟩ := X_dvd_iff.mpr b
  rw [h,subst_mul (HasSubst.of_constantCoeff_zero' a),subst_X (HasSubst.of_constantCoeff_zero' a)]
  exact dvd_mul_right _ _

/-- Divisibility is over the original ring, even when the common logarithm
and its scalar multiple are only defined over the field. -/
theorem integralOrbit_pow_dvd (h : R →+* K) (inj : Function.Injective h)
    (E W : PowerSeries R) (e0 : constantCoeff E=1) (e1 : IsUnit (coeff 1 (E-1)))
    (w0 : constantCoeff W=1) (L : PowerSeries K) (z : constantCoeff L=0) (s : K)
    (e : E.map h=subst L (exp K)) (w : W.map h=subst (C s*L) (exp K)) (m : ℕ) :
    E^m-1 ∣ W^m-1 := by
  let t := E^m-1
  let J := (E-1).substInvOfIsUnit e1
  let y : PowerSeries R := subst t J
  have t0 : constantCoeff t=0 := by simp [t,e0]
  have j0 : constantCoeff J=0 := constantCoeff_substInvOfIsUnit _ _
  have y0 : constantCoeff y=0 := constantCoeff_subst_eq_zero t0 J j0
  let hy := HasSubst.of_constantCoeff_zero' y0
  let S : PowerSeries R → PowerSeries R := subst y
  have sy1 : subst y (1 : PowerSeries R)=1 := by rw [←coe_substAlgHom hy,map_one]
  have Ey : S E=E^m := by
    have inv := subst_substInvOfIsUnit_right (E-1) (by simp [e0]) e1
    have q := congrArg (subst t) inv
    rw [subst_comp_subst_apply (HasSubst.substInvOfIsUnit _ _) (HasSubst.of_constantCoeff_zero' t0),
      subst_X (HasSubst.of_constantCoeff_zero' t0)] at q
    change S (E-1)=E^m-1 at q
    change subst y (E-1)=E^m-1 at q
    rw [subst_sub hy,sy1] at q
    exact sub_left_inj.mp q
  let Y : PowerSeries K := y.map h
  have Y0 : constantCoeff Y=0 := mapped_const_zero h y0
  let hy' := HasSubst.of_constantCoeff_zero' Y0
  let T : PowerSeries K → PowerSeries K := subst Y
  have transport (f : PowerSeries R) : (S f).map h=T (f.map h) :=
    map_subst (h:=h) hy f
  have exp_subst (A : PowerSeries K) (a : constantCoeff A=0) :
      T (formalExp A)=formalExp (T A) :=
    subst_comp_subst_apply (R:=K) (S:=K) (T:=K) (HasSubst.of_constantCoeff_zero' a) hy' (exp K)
  have leq : T L=m • L := by
    apply formalExp_inj (constantCoeff_subst_eq_zero Y0 _ z) (by simp [z])
    change E.map h=formalExp L at e
    rw [←exp_subst L z,formalExp_nsmul L z,←e,←transport,Ey,map_pow]
  have sz : constantCoeff (C s*L)=0 := by simp [z]
  have Wy : S W=W^m := by
    apply map_injective h inj
    rw [transport,map_pow,w,show subst (C s*L) (exp K)=formalExp (C s*L) from rfl,
      exp_subst _ sz,←formalExp_nsmul _ sz]
    change formalExp (subst Y (C s*L))=_
    rw [subst_mul hy',show subst Y L=m • L from leq]
    congr 1
    change (subst Y (C s))*(m • L)=_
    rw [subst_C,nsmul_eq_mul,nsmul_eq_mul]
    change C s*((m:PowerSeries K)*L)=(m:PowerSeries K)*(C s*L)
    ring
  have dvdY := subst_dvd t J t0 j0
  have dvdW := subst_dvd y (W-1) y0 (by simp [w0])
  change y ∣ S (W-1) at dvdW
  change y ∣ subst y (W-1) at dvdW
  rw [subst_sub hy,sy1,show subst y W=W^m from Wy] at dvdW
  exact dvdY.trans dvdW

end DimensionGrowth.BettiPhaseGraph
