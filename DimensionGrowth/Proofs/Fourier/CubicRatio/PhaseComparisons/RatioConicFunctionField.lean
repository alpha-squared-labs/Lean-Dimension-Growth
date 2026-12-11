/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioCurveQuotients
public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioSchemePullback
import all DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioSchemePullback
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Algebra.Polynomial.SpecificDegree

/-! A function-field realization of the second ratio cover, over the
rational coordinate ρ. The torus coordinate λ is transcendental over
the constants and generates an extension of degree at most two over k(ρ). -/
@[expose] public noncomputable section
open Polynomial Module
open scoped IntermediateField
namespace DimensionGrowth
universe u
variable {k : Type u} [Field k]
local notation "K" => RatFunc k
local notation "Ω" => AlgebraicClosure (RatFunc k)

def ratioConicRadicand (U : k) : K :=
  RatFunc.X*(1-RatFunc.X)/algebraMap k K U

def ratioConicSquareRoot (U : k) : Ω :=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω (ratioConicRadicand U)) zero_lt_two)

private theorem squareRoot_sq (U : k) : ratioConicSquareRoot U ^ 2=algebraMap K Ω (ratioConicRadicand U) :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω (ratioConicRadicand U)) zero_lt_two)

abbrev ratioConicFunctionField (U : k) := K⟮ratioConicSquareRoot U⟯

def ratioConicFunctionFieldLambda (U : k) : ratioConicFunctionField U :=
  ⟨ratioConicSquareRoot U,IntermediateField.mem_adjoin_simple_self _ _⟩

private theorem root_relation (U : k) (hU : U≠0) :
    algebraMap K Ω (algebraMap k K U)*ratioConicSquareRoot U^2 =
      algebraMap K Ω (RatFunc.X*(1-RatFunc.X)) := by
  rw [squareRoot_sq,←map_mul]
  congr 1
  change algebraMap k K U * ((RatFunc.X*(1-RatFunc.X))/algebraMap k K U)=_
  rw [mul_comm,div_mul_cancel₀ _ ((map_ne_zero (algebraMap k K)).mpr hU)]

theorem ratioConicFunctionField_relation (U : k) (hU : U≠0) :
    algebraMap k (ratioConicFunctionField U) U*(ratioConicFunctionFieldLambda U)^2 =
      algebraMap K (ratioConicFunctionField U) RatFunc.X*(1-algebraMap K (ratioConicFunctionField U) RatFunc.X) := by
  apply Subtype.ext
  change algebraMap k Ω U*(ratioConicSquareRoot U)^2=algebraMap K Ω RatFunc.X*(1-algebraMap K Ω RatFunc.X)
  simpa only [IsScalarTower.algebraMap_apply k K Ω,map_mul,map_sub,map_one] using root_relation U hU

/-- This holds over any constant field, including a non-algebraically-closed field. -/
theorem ratioConicFunctionField_transcendental (U : k) (hU : U≠0) :
    Transcendental k (ratioConicFunctionFieldLambda U) := by
  let L := ratioConicFunctionField U
  let r := algebraMap K L RatFunc.X
  have tr : Transcendental k r := (transcendental_algebraMap_iff (algebraMap K L).injective).mpr RatFunc.transcendental_X
  let q : k[X] := X-X^2
  have degree : q.natDegree=2 := by
    change (X-X^2 : k[X]).natDegree=2
    rw [natDegree_sub_eq_right_of_natDegree_lt] <;> simp
  have tq : Transcendental k q := q.transcendental (by omega) (by
    rw [mem_nonZeroDivisors_iff_ne_zero,leadingCoeff_ne_zero]
    exact fun zero ↦ by simp [zero] at degree)
  have nonconstant := tr.aeval_of_transcendental tq
  intro alg
  apply nonconstant
  have e : aeval r q=r*(1-r) := by simp [q];ring
  rw [e,←show algebraMap k L U*(ratioConicFunctionFieldLambda U)^2=r*(1-r) from ratioConicFunctionField_relation U hU]
  exact (isAlgebraic_algebraMap U).mul (alg.pow 2)

def ratioConicFunctionFieldUnit (U : k) (hU : U≠0) : (ratioConicFunctionField U)ˣ :=
  Units.mk0 (ratioConicFunctionFieldLambda U) (fun eq ↦ ratioConicFunctionField_transcendental U hU (eq ▸ isAlgebraic_zero))

theorem ratioConicFunctionField_torusRelation (U : k) (hU : U≠0) :
    let r := algebraMap K (ratioConicFunctionField U) RatFunc.X
    r*(1-r)=LaurentPolynomial.eval₂ (algebraMap k (ratioConicFunctionField U))
      (ratioConicFunctionFieldUnit U hU) (ratioTorusCoefficient U true) := by
  simp only [ratioTorusCoefficient,ite_true,map_mul,map_pow,LaurentPolynomial.eval₂_C,
    LaurentPolynomial.eval₂_T,zpow_one]
  exact (ratioConicFunctionField_relation U hU).symm

private theorem root_integral (U : k) : IsIntegral K (ratioConicSquareRoot U) :=
  ⟨X^2-C (ratioConicRadicand U),monic_X_pow_sub_C _ (by decide),by simp [squareRoot_sq]⟩

theorem ratioConicFunctionField_finiteDimensional (U : k) : FiniteDimensional K (ratioConicFunctionField U) :=
  IntermediateField.adjoin.finiteDimensional (root_integral U)

theorem ratioConicFunctionField_finrank (U : k) : finrank K (ratioConicFunctionField U)≤2 := by
  change finrank K K⟮ratioConicSquareRoot U⟯≤2
  rw [IntermediateField.adjoin.finrank (root_integral U)]
  let q : K[X] := X^2-C (ratioConicRadicand U)
  have monic : q.Monic := monic_X_pow_sub_C _ (by decide)
  have root : aeval (ratioConicSquareRoot U) q=0 := by simp [q,squareRoot_sq]
  simpa only [q,natDegree_X_pow_sub_C] using natDegree_le_of_dvd (minpoly.dvd _ _ root) monic.ne_zero

theorem ratioConicFunctionField_irreducible (p : ℕ) [Fact p.Prime] [CharP k p] (odd : 2<p)
    (U κ : k) (hU : U≠0) (hκ : κ≠0) :
    Irreducible (X^p-X-C (algebraMap k (ratioConicFunctionField U) κ*
      (1-2*algebraMap K (ratioConicFunctionField U) RatFunc.X)) : Polynomial (ratioConicFunctionField U)) := by
  have ir := ratioConic_involution_irreducible p odd U κ hU hκ _ (root_relation U hU)
  simpa only [map_mul,map_sub,map_ofNat,map_one,←IsScalarTower.algebraMap_apply k K (ratioConicFunctionField U)] using ir

theorem ratioConicFunctionField_noASRoot (p : ℕ) [Fact p.Prime] [CharP k p] (odd : 2<p)
    (U κ : k) (hU : U≠0) (hκ : κ≠0) (y : ratioConicFunctionField U) :
    y^p-y≠algebraMap k (ratioConicFunctionField U) κ*(1-2*algebraMap K (ratioConicFunctionField U) RatFunc.X) := by
  let b := algebraMap k (ratioConicFunctionField U) κ*(1-2*algebraMap K (ratioConicFunctionField U) RatFunc.X)
  let q : Polynomial (ratioConicFunctionField U) := X^p-X-C b
  have ir : Irreducible q := ratioConicFunctionField_irreducible p odd U κ hU hκ
  have deg : q.natDegree=p := by rw [show q=X^p-X-C b from rfl,natDegree_sub_C,natDegree_X_pow_sub_X (by omega)]
  intro eq
  apply ir.not_isRoot_of_natDegree_ne_one (by omega) (x:=y)
  change eval y (X^p-X-C b)=0
  simpa only [eval_sub,eval_pow,eval_X,eval_C] using (show y^p-y-b=0 from sub_eq_zero.mpr eq)

end DimensionGrowth
