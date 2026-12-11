/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.Tori.RatioTorusFractionCoordinates
public import Mathlib.FieldTheory.Finite.Basic
import TauCeti.FieldTheory.ArtinSchreier.Basic

/-! The deck difference of κρ on the actual ratio function fields has
nontrivial Artin–Schreier class for every nonzero finite-field multiple. -/
public noncomputable section
open Polynomial Module
namespace DimensionGrowth
universe u v
variable {K : Type u} [Field K] (U : K) (conic : Bool)
local notation "R" => LaurentPolynomial K
local notation "S" => ratioTorusSource U conic
local notation "ρ" => AdjoinRoot.root (X^2-(X-C (ratioTorusCoefficient U conic)))
variable [IsDomain (ratioTorusSource U conic)]
local notation "L" => FractionRing (S)

private theorem fraction_noRoot_from_coordinates {p : ℕ} {E : Type v} [Field E] [Algebra K E]
    (v : Eˣ) (r : E) (trans : Transcendental K (v:E))
    (rel : r*(1-r)=LaurentPolynomial.eval₂ (algebraMap K E) v (ratioTorusCoefficient U conic))
    (a : K) (no : ∀ z : E,z^p-z≠algebraMap K E a * (1-2*r)) (w : L) :
    w^p-w≠algebraMap (S) (L) (algebraMap (R) (S) (LaurentPolynomial.C a)*(1-2*(ρ))) := by
  obtain ⟨φ,root,coef⟩ := ratioTorusFraction_coordinates U conic v r trans rel
  have constant := coef (LaurentPolynomial.C a)
  rw [LaurentPolynomial.eval₂_C] at constant
  intro eq
  apply no (φ w)
  have h := congrArg φ eq
  simpa only [map_sub,map_pow,map_mul,map_one,map_ofNat,root,constant] using h

/-- Every nonzero constant multiple of the difference has no Artin–Schreier
root in the original fraction field, on either chart. -/
theorem ratioTorusFraction_constant_noASRoot {p : ℕ} [Fact p.Prime] [CharP K p]
    (odd : 2<p) (hU : U≠0) (a : K) (ha : a≠0) (w : L) :
    w^p-w≠algebraMap (S) (L) (algebraMap (R) (S) (LaurentPolynomial.C a)*(1-2*(ρ))) := by
  cases conic with
  | false =>
    apply fraction_noRoot_from_coordinates U false (ratioFirstFunctionFieldUnit U hU) RatFunc.X
      (ratioFirstFunctionField_transcendental U hU) (ratioFirstFunctionField_torusRelation U hU) a _ w
    have ir := ratioCurve_involution_irreducible (E:=RatFunc K) (by simp) p odd a ha
    simpa only [Algebra.algebraMap_self_apply] using
      (TauCeti.ArtinSchreier.irreducible_X_pow_sub_X_sub_C_iff p).mp ir
  | true =>
    exact fraction_noRoot_from_coordinates U true (ratioConicFunctionFieldUnit U hU) _
      (ratioConicFunctionField_transcendental U hU) (ratioConicFunctionField_torusRelation U hU) a
      (ratioConicFunctionField_noASRoot p odd U a hU ha) w

/-- Every finite constant remains a constant of the Laurent polynomial
ring, independently of the algebra structure chosen on that ring. -/
private theorem finiteConstant_in_base {k : Type v} [Field k] [Fintype k]
    [Algebra k (LaurentPolynomial K)] [IsAlgClosed K] (h : k) :
    ∃ a : K,LaurentPolynomial.C a=algebraMap k (LaurentPolynomial K) h := by
  let x := algebraMap k (LaurentPolynomial K) h
  let q := Fintype.card k
  have card : 1<q := Fintype.one_lt_card
  have int : IsIntegral K x := by
    refine ⟨X^q-X,monic_X_pow_sub (by rw [degree_X];exact WithBot.coe_lt_coe.mpr card),?_⟩
    change aeval x (X^q-X : K[X])=0
    simp only [aeval_sub,map_pow,aeval_X,sub_eq_zero]
    exact (map_pow (algebraMap k (LaurentPolynomial K)) h q).symm.trans (congrArg _ (FiniteField.pow_card h))
  let f := minpoly K x
  have mono : f.Monic := minpoly.monic int
  have deg : f.degree=1 := IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible int)
  have root : aeval x f=0 := minpoly.aeval K x
  rw [eq_X_add_C_of_degree_eq_one deg,mono.leadingCoeff,C_1,one_mul,aeval_add,aeval_X,aeval_C,add_eq_zero_iff_eq_neg] at root
  exact ⟨-(f.coeff 0),(map_neg (algebraMap K (LaurentPolynomial K)) _).trans root.symm⟩

/-- Evaluation at the torus unit recovers the characteristic of the
geometric constant field from the given action of finite constants. -/
theorem ratioTorus_constantField_charP (k : Type v) [Field k] [Algebra k (LaurentPolynomial K)]
    (p : ℕ) [CharP k p] : CharP K p := by
  let j : k →+* K := (LaurentPolynomial.eval₂ (RingHom.id K) 1).comp (algebraMap k (LaurentPolynomial K))
  exact charP_of_injective_ringHom j.injective p

/-- The full hypothesis of the finite étale character's deck test, including
every nonzero multiplier in a possibly nonprime finite field. -/
theorem ratioTorusFraction_traceMultiples_noASRoot {k : Type v} [Field k] [Fintype k]
    [Algebra k (LaurentPolynomial K)] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP k p]
    (odd : 2<p) (hU : U≠0) (κ : K) (hκ : κ≠0) (h : k) (nh : h≠0) (w : L) :
    w^p-w≠algebraMap k (L) h * algebraMap (S) (L) (algebraMap (R) (S) (LaurentPolynomial.C κ)*(1-2*(ρ))) := by
  let _ : CharP K p := ratioTorus_constantField_charP (K:=K) k p
  obtain ⟨a,atR⟩ := finiteConstant_in_base (K:=K) h
  have nz : a≠0 := fun zero ↦ (map_ne_zero (algebraMap k (R))).mpr nh (by simpa [zero] using atR.symm)
  have atL : algebraMap k (L) h=algebraMap (S) (L) (algebraMap (R) (S) (LaurentPolynomial.C a)) := by
    rw [atR,←IsScalarTower.algebraMap_apply k (R) (S),←IsScalarTower.algebraMap_apply k (S) (L)]
  intro eq
  apply ratioTorusFraction_constant_noASRoot U conic odd hU (a*κ) (mul_ne_zero nz hκ) w
  rw [eq,atL]
  simp only [map_mul,mul_assoc]

/-- Irreducibility for the deck difference δ(κρ)−κρ, expressed using
the actual deck automorphism and the original function field. -/
theorem ratioTorusFraction_deckMultiples_irreducible {k : Type v} [Field k] [Fintype k]
    [Algebra k (LaurentPolynomial K)] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP k p]
    (odd : 2<p) (hU : U≠0) (κ : K) (hκ : κ≠0) (h : k) (nh : h≠0) :
    let r : S := algebraMap (R) (S) (LaurentPolynomial.C κ)*(ρ)
    Irreducible (X^p-X-C (algebraMap k (L) h * algebraMap (S) (L) (ratioTorusDeck U conic r-r)) : Polynomial (L)) := by
  let : CharP (L) p := charP_of_injective_algebraMap (algebraMap k (L)).injective p
  intro r
  have diff : ratioTorusDeck U conic r-r=algebraMap (R) (S) (LaurentPolynomial.C κ)*(1-2*(ρ)) := by
    dsimp only [r]
    rw [map_mul,AlgEquiv.commutes,ratioTorusDeck_root];ring
  rw [diff]
  exact TauCeti.ArtinSchreier.irreducible_X_pow_sub_X_sub_C p (ratioTorusFraction_traceMultiples_noASRoot U conic odd hU κ hκ h nh)

end DimensionGrowth
