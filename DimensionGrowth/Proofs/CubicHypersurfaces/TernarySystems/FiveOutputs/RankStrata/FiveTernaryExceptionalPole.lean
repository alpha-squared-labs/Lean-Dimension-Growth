/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryExceptionalPhase
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import TauCeti.FieldTheory.ArtinSchreier.Basic

/-! A nonzero residual pure cubic gives a genuine simple pole on the
exceptional surface. The pole is detected over k(y), even after any
constant-field extension or additive constant twist. -/

public noncomputable section
open Polynomial WithZero IsDedekindDomain.HeightOneSpectrum
open scoped Polynomial
namespace DimensionGrowth

variable {k : Type} [Field k]

private theorem simplePole_not_powerSub {L : Type} [Field L] (v : Valuation L ℤᵐ⁰) (f : L)
    (pole : v f=exp (1:ℤ)) (p : ℕ) (hp : 2≤p) (w : L) : w^p-w≠f := by
  intro eq
  by_cases integral : v w≤1
  · have bound := v.map_sub_le (x:=w^p) (y:=w) (show v (w^p)≤1 by rw [map_pow];exact pow_le_one₀ zero_le integral) integral
    rw [eq,pole] at bound
    simp at bound
  have high := lt_of_not_ge integral
  have nz : v w≠0 := ne_of_gt (zero_lt_one.trans high)
  let d := WithZero.log (v w)
  have vd : v w=exp d := (WithZero.exp_log nz).symm
  have dpos : 0<d := WithZero.one_lt_exp_iff.mp (vd ▸ high)
  have larger : v w<v (w^p) := by
    rw [map_pow,vd,←exp_nsmul,exp_lt_exp,nsmul_eq_mul]
    have pl : (1:ℤ)<p := by exact_mod_cast (show 1<p by omega)
    simpa using mul_lt_mul_of_pos_right pl dpos
  have order := (v.map_sub_eq_of_lt_left larger).symm.trans ((congrArg v eq).trans pole)
  rw [map_pow,vd,←exp_nsmul] at order
  have prod : (p:ℤ)*d=1 := congrArg WithZero.log order
  have two : (2:ℤ)≤p := by exact_mod_cast hp
  nlinarith [mul_le_mul_of_nonneg_left (show (1:ℤ)≤d by omega) (show (0:ℤ)≤p by positivity)]

private theorem polynomial_unitAtZero (f : k[X]) (value : f.eval 0≠0) :
    (idealX k).valuation (RatFunc k) (algebraMap k[X] (RatFunc k) f)=1 := by
  rw [valuation_of_algebraMap,intValuation_eq_one_iff,idealX_span,Ideal.mem_span_singleton,X_dvd_iff,
    coeff_zero_eq_eval_zero]
  exact value

/-- The s-adic valuation of the full phase is exp(1), in multiplicative
valuation notation, for every choice of the linear frequency functions. -/
theorem fiveTernary_exceptionalPhase_simplePole (a μ δ κ M D E y : k)
    (nk : κ≠0) (ny : y≠0) (slope : μ*y-δ≠0) :
    (idealX k).valuation (RatFunc k)
      (squareCentrePhase (RatFunc.C a) (RatFunc.C μ) (RatFunc.C δ) (RatFunc.C κ)
        (RatFunc.C M) (RatFunc.C D) (RatFunc.C E) RatFunc.X (RatFunc.C y))=exp (1:ℤ) := by
  let f := squareCentrePhaseNumerator (C a) (C μ) (C δ) (C κ) (C M) (C D) (C E) (X : k[X]) (C y)
  let g : k[X] := C y*(X+1)
  let R := algebraMap k[X] (RatFunc k)
  have evalf : f.eval 0 = y*(κ*y^2*(μ*y-δ)) := by
    simp [f,squareCentrePhaseNumerator]
    ring
  have nf := polynomial_unitAtZero f (evalf ▸ mul_ne_zero ny (mul_ne_zero (mul_ne_zero nk (pow_ne_zero _ ny)) slope))
  have ng := polynomial_unitAtZero g (by simpa [g] using ny)
  have plus : (RatFunc.X : RatFunc k)+1≠0 := by
    have np : (X+1 : k[X])≠0 := fun h ↦ (one_ne_zero : (1:k)≠0) (by simpa using congrArg (Polynomial.eval (0:k)) h)
    simpa using RatFunc.algebraMap_ne_zero np
  have nzY : (RatFunc.C y : RatFunc k)≠0 := (_root_.map_ne_zero _).mpr ny
  rw [squareCentrePhase_fraction _ _ _ _ _ _ _ _ _ RatFunc.X_ne_zero plus nzY]
  have num : R f=squareCentrePhaseNumerator (RatFunc.C a) (RatFunc.C μ) (RatFunc.C δ) (RatFunc.C κ)
      (RatFunc.C M) (RatFunc.C D) (RatFunc.C E) RatFunc.X (RatFunc.C y) := by
    simp only [R,f,squareCentrePhaseNumerator,map_add,map_mul,map_sub,map_pow,map_one,map_ofNat,
      RatFunc.algebraMap_C,RatFunc.algebraMap_X,map_neg]
  have den : RatFunc.C y*RatFunc.X*(RatFunc.X+1)=R g*RatFunc.X := by
    simp [R,g];ring
  rw [←num,den,map_div₀,map_mul,nf,ng,one_mul,valuation_X_eq_neg_one,one_div,←exp_neg]
  norm_num

/-- The phase as an element of k(y)(s). Arbitrary coefficient fields k
are allowed, in particular algebraic closures of residue fields. -/
@[expose] def squareCentreGenericPhase (a μ δ κ M D E : k) : RatFunc (RatFunc k) :=
  let ι := (RatFunc.C : RatFunc k →+* RatFunc (RatFunc k)).comp RatFunc.C
  squareCentrePhase (ι a) (ι μ) (ι δ) (ι κ) (ι M) (ι D) (ι E) RatFunc.X (RatFunc.C RatFunc.X)

theorem fiveTernary_exceptionalPhase_notArtinSchreier (a μ δ κ M D E : k)
    (nd : δ≠0) (nk : κ≠0) (p : ℕ) (hp : 2≤p) (w : RatFunc (RatFunc k)) :
    w^p-w≠squareCentreGenericPhase a μ δ κ M D E := by
  have slope : (RatFunc.C μ : RatFunc k)*RatFunc.X-RatFunc.C δ≠0 := by
    have nz : (C μ*X-C δ : k[X])≠0 := by
      intro eq
      exact nd (by simpa using congrArg (Polynomial.eval (0:k)) eq)
    simpa using RatFunc.algebraMap_ne_zero nz
  exact simplePole_not_powerSub _ _ (fiveTernary_exceptionalPhase_simplePole _ _ _ _ _ _ _ _
    ((_root_.map_ne_zero _).mpr nk) RatFunc.X_ne_zero slope) p hp w

end DimensionGrowth
