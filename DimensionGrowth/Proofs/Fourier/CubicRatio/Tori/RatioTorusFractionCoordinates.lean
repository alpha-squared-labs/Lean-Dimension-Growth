/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioConicFunctionField
public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioGeometricFundamentalGroup
import all DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioSchemePullback
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Algebraic.Integral

/-! Embedding each actual ratio function field by its two affine coordinates. -/
@[expose] public noncomputable section
open Polynomial Module
namespace DimensionGrowth
universe u v
variable {k : Type u} [Field k]
local notation "R" => LaurentPolynomial k
variable (U : k) (conic : Bool)
local notation "P" => X^2-(X-C (ratioTorusCoefficient U conic))
local notation "S" => ratioTorusSource U conic

/-- Transcendence makes evaluation of the torus coordinate injective.
The monic integral extension then has zero kernel, so the homomorphism
extends to the actual field of fractions of the ratio coordinate ring. -/
theorem ratioTorusFraction_coordinates [IsDomain (ratioTorusSource U conic)]
    {E : Type v} [Field E] [Algebra k E] (v : Eˣ) (r : E) (trans : Transcendental k (v:E))
    (rel : r*(1-r)=LaurentPolynomial.eval₂ (algebraMap k E) v (ratioTorusCoefficient U conic)) :
    ∃ φ : FractionRing (S) →+* E,
      φ (algebraMap (S) (FractionRing (S)) (AdjoinRoot.root (P)))=r ∧
      ∀ c : R,φ (algebraMap (S) (FractionRing (S)) (algebraMap R (S) c))=
        LaurentPolynomial.eval₂ (algebraMap k E) v c := by
  let ev := LaurentPolynomial.eval₂ (algebraMap k E) v
  have evInj : Function.Injective ev := by
    rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (X:k[X]))]
    intro x y
    change x.toLaurent=y.toLaurent ↔ ev x.toLaurent=ev y.toLaurent
    rw [Polynomial.toLaurent_inj,LaurentPolynomial.eval₂_toLaurent,LaurentPolynomial.eval₂_toLaurent]
    exact (transcendental_iff_injective.mp trans).eq_iff.symm
  have root : (P).eval₂ ev r=0 := by
    simp only [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C]
    change r^2-(r-ev (ratioTorusCoefficient U conic))=0
    rw [←rel];ring
  let lift : (S) →+* E := AdjoinRoot.lift ev r root
  have restrict (c : R) : lift (algebraMap R (S) c)=ev c := AdjoinRoot.lift_of root
  have monic : (P).Monic := monic_X_pow_sub (by rw [degree_X_sub_C];norm_num)
  let _ : Module.Finite R (S) := monic.finite_adjoinRoot
  have inject : Function.Injective lift := by
    apply (RingHom.injective_iff_ker_eq_bot _).mpr
    have ker : (RingHom.ker lift).under R=⊥ := by
      apply bot_unique
      intro c hc
      change lift (algebraMap R (S) c)=0 at hc
      exact evInj ((restrict c).symm.trans (hc.trans ev.map_zero.symm))
    exact Ideal.eq_bot_of_under_eq_bot ker
  refine ⟨IsFractionRing.lift inject,?_,?_⟩
  · rw [IsFractionRing.lift_algebraMap];exact AdjoinRoot.lift_root root
  intro c
  rw [IsFractionRing.lift_algebraMap]
  exact restrict c

local notation "F" => RatFunc k

theorem ratioProduct_transcendental : Transcendental k ((RatFunc.X:F)*(1-RatFunc.X)) := by
  let q : k[X] := X-X^2
  have deg : q.natDegree=2 := by
    change (X-X^2 : k[X]).natDegree=2
    rw [natDegree_sub_eq_right_of_natDegree_lt] <;> simp
  have tq : Transcendental k q := q.transcendental (by omega) (by
    rw [mem_nonZeroDivisors_iff_ne_zero,leadingCoeff_ne_zero]
    exact fun zero ↦ by simp [zero] at deg)
  have e : aeval (RatFunc.X:F) q=RatFunc.X*(1-RatFunc.X) := by simp [q];ring
  exact e ▸ RatFunc.transcendental_X.aeval_of_transcendental tq

/-- On the first chart the torus coordinate is U/(ρ(1−ρ)). -/
def ratioFirstFunctionFieldUnit (hU : U≠0) : Fˣ :=
  Units.mk0 (algebraMap k F U/(RatFunc.X*(1-RatFunc.X)))
    (div_ne_zero ((_root_.map_ne_zero (algebraMap k F)).mpr hU) (fun eq ↦ ratioProduct_transcendental (k:=k) (eq ▸ isAlgebraic_zero)))

theorem ratioFirstFunctionField_transcendental (hU : U≠0) :
    Transcendental k (ratioFirstFunctionFieldUnit U hU : F) := by
  let s : F := RatFunc.X*(1-RatFunc.X)
  intro alg
  apply ratioProduct_transcendental (k:=k)
  change IsAlgebraic k s
  have eq : algebraMap k F U*(ratioFirstFunctionFieldUnit U hU : F)⁻¹=s := by
    change algebraMap k F U*(algebraMap k F U/s)⁻¹=s
    rw [inv_div,mul_comm (algebraMap k F U),div_mul_cancel₀ _ ((_root_.map_ne_zero (algebraMap k F)).mpr hU)]
  exact eq ▸ (isAlgebraic_algebraMap U).mul alg.inv

theorem ratioFirstFunctionField_torusRelation (hU : U≠0) :
    (RatFunc.X:F)*(1-RatFunc.X) = LaurentPolynomial.eval₂ (algebraMap k F)
      (ratioFirstFunctionFieldUnit U hU) (ratioTorusCoefficient U false) := by
  simp only [ratioTorusCoefficient,Bool.false_eq_true,ite_false,map_mul,LaurentPolynomial.eval₂_C,
    LaurentPolynomial.eval₂_T,zpow_neg_one,Units.val_inv_eq_inv_val]
  change _=algebraMap k F U*(algebraMap k F U/(RatFunc.X*(1-RatFunc.X)))⁻¹
  rw [inv_div,mul_comm (algebraMap k F U),div_mul_cancel₀ _ ((_root_.map_ne_zero (algebraMap k F)).mpr hU)]

end DimensionGrowth
