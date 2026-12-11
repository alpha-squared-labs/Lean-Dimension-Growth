/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.EllipticCurves.EllipticHalvingCover
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Frobenius.Fixed
public import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic

/-! Computing the degree of one minus arithmetic Frobenius on the
Kummer line of a smooth Weierstrass curve over an odd finite field. -/

@[expose] public noncomputable section
open Polynomial WeierstrassCurve
open scoped Classical WeierstrassCurve
open DimensionGrowth.EllipticQuadraticPointCount (curve rhs affinePoints)
open DimensionGrowth.EllipticHalving (cubic cubic_degree)
namespace DimensionGrowth.EllipticKummerFrobenius

variable {k : Type} [Field k] [Fintype k]

def finiteFieldPolynomial (k : Type) [Field k] [Fintype k] : k[X] := X^(Fintype.card k)-X

def numerator (a b c : k) : k[X] :=
  let f := cubic a b c
  f * (f^(Fintype.card k / 2)+1)^2 - (C a+X+X^(Fintype.card k))*(finiteFieldPolynomial k)^2

def oneSubX (a b c : k) : RatFunc k :=
  algebraMap k[X] _ (numerator a b c) / algebraMap k[X] _ ((finiteFieldPolynomial k)^2)

private theorem h_ne : finiteFieldPolynomial k ≠ 0 := X_pow_sub_X_ne_zero Fintype.one_lt_card

private theorem h_root (x : k) : (finiteFieldPolynomial k).eval x = 0 := by
  simp [finiteFieldPolynomial,FiniteField.pow_card]

private theorem h_order (x : k) : (finiteFieldPolynomial k).rootMultiplicity x = 1 := by
  rw [← count_roots]
  simp [finiteFieldPolynomial,FiniteField.roots_X_pow_card_sub_X]

private theorem h_splits : (finiteFieldPolynomial k).Splits := by
  rw [splits_iff_card_roots]
  simp [finiteFieldPolynomial,FiniteField.roots_X_pow_card_sub_X,natDegree_X_pow_sub_X Fintype.one_lt_card]

private theorem numerator_degree (a b c : k) (odd : ringChar k ≠ 2) :
    (numerator a b c).natDegree = 2*Fintype.card k+1 := by
  let f := cubic a b c
  let q := Fintype.card k
  let m := q/2
  have large : 1 < q := Fintype.one_lt_card
  have parity : q%2=1 := FiniteField.odd_card_of_char_ne_two odd
  have qrel : m*2+1=q := by dsimp only [m]; omega
  have eq₁ : f * (f^m)^2 = f^q := by rw [←pow_mul,←pow_succ',qrel]
  have eq₂ : f^q = (X^q)^3+C a*(X^q)^2+C b*X^q+C c := by
    rw [← FiniteField.Polynomial.expand_card]
    simp [f,cubic,q]
  let tail : k[X] := (X^2+2*C a*X+C b)*X^q + 2*f^(m+1) + C b*X + 2*C c
  have main : numerator a b c = X^(2*q+1) + tail := by
    change f*(f^m+1)^2-(C a+X+X^q)*(X^q-X)^2=_
    have form : f*(f^m+1)^2 = f^q+2*f^(m+1)+f := by rw [←eq₁,pow_succ f m]; ring
    rw [form,eq₂,show 2*q+1=q*2+1 by omega,pow_succ (X:k[X]) (q*2), pow_mul (X:k[X]) q 2]
    dsimp [tail,f,cubic]
    ring
  have size : tail.natDegree ≤ 2*q := by
    dsimp only [tail,f,cubic]
    compute_degree; omega
  rw [main,natDegree_add_eq_left_of_natDegree_lt,natDegree_X_pow]
  rw [natDegree_X_pow]
  omega

private theorem denominator_order (N : k[X]) (hn : N ≠ 0) (x : k) :
    let R := algebraMap k[X] (RatFunc k) N / algebraMap k[X] (RatFunc k) ((finiteFieldPolynomial k)^2)
    R.denom.rootMultiplicity x = 2 - N.rootMultiplicity x := by
  intro R
  have hh := pow_ne_zero 2 (h_ne (k:=k))
  have nz : R ≠ 0 := div_ne_zero (RatFunc.algebraMap_ne_zero hn) (RatFunc.algebraMap_ne_zero hh)
  have eq := (RatFunc.num_mul_eq_mul_denom_iff (x:=R) (p:=N) hh).mpr rfl
  have order := congrArg (rootMultiplicity x) eq
  rw [rootMultiplicity_mul (mul_ne_zero (RatFunc.num_ne_zero nz) hh),
    rootMultiplicity_mul (mul_ne_zero hn R.denom_ne_zero),
    pow_two, rootMultiplicity_mul (mul_ne_zero h_ne h_ne), h_order] at order
  have copr : R.num.rootMultiplicity x = 0 ∨ R.denom.rootMultiplicity x = 0 := by
    by_contra! bad
    have num : R.num.eval x=0 := (rootMultiplicity_pos (RatFunc.num_ne_zero nz)).mp (Nat.pos_of_ne_zero bad.1)
    have den : R.denom.eval x=0 := (rootMultiplicity_pos R.denom_ne_zero).mp (Nat.pos_of_ne_zero bad.2)
    obtain ⟨u,v,bez⟩ := RatFunc.isCoprime_num_denom R
    have hz := congrArg (Polynomial.eval x) bez
    simp [num,den] at hz
  omega

private theorem affine_poles (a b c : k) [(curve a b c).IsElliptic] (odd : ringChar k ≠ 2) (x : k) :
    (oneSubX a b c).denom.rootMultiplicity x =
      {y : k | y^2 = (cubic a b c).eval x}.toFinset.card := by
  let f := cubic a b c
  let m := Fintype.card k/2
  let J := f^m + 1
  let N := numerator a b c
  have two := Ring.two_ne_zero odd
  let : NeZero (2:k) := ⟨two⟩
  have non : N ≠ 0 := fun h ↦ by
    have d := numerator_degree a b c odd
    change N.natDegree = _ at d
    rw [h,natDegree_zero] at d
    omega
  have value : N.eval x = f.eval x * (J.eval x)^2 := by simp [N,numerator,J,f,m,h_root]
  have diff : N.derivative.eval x =
      f.derivative.eval x * (J.eval x)^2 + f.eval x * (2*J.eval x*J.derivative.eval x) := by
    change (derivative (f * J^2 - _ * (finiteFieldPolynomial k)^2)).eval x = _
    simp [derivative_mul,derivative_pow,h_root]
  have euler : J.eval x = (quadraticChar k (f.eval x) : k)+1 := by
    rw [quadraticChar_eq_pow_of_char_ne_two' odd]
    simp [J,m]
  have sqrtCount := quadraticChar_card_sqrts odd (f.eval x)
  change (oneSubX a b c).denom.rootMultiplicity x = {y : k | y^2 = f.eval x}.toFinset.card
  rw [show (oneSubX a b c).denom.rootMultiplicity x = 2-N.rootMultiplicity x from denominator_order N non x]
  by_cases zero : f.eval x = 0
  · have sep : f.Separable := (cubic_degree a b c).1.etale_adjoinRoot_iff.mp
      (EllipticHalving.cubic_finiteEtale a b c inferInstance).1
    have deriv : f.derivative.eval x ≠ 0 := by
      simpa using sep.eval₂_derivative_ne_zero (RingHom.id k) (by simpa using zero)
    have j : J.eval x = 1 := by simpa [zero] using euler
    have root : N.IsRoot x := by simp [IsRoot,value,zero]
    have simple : ¬ N.derivative.IsRoot x := by simpa [IsRoot,diff,zero,j] using deriv
    have pos := (rootMultiplicity_pos non).mpr root
    have le : ¬ 1 < N.rootMultiplicity x := fun h ↦ simple ((one_lt_rootMultiplicity_iff_isRoot non).mp h).2
    have count : quadraticChar k (f.eval x) = 0 := by simp [zero]
    rw [count] at sqrtCount
    omega
  · by_cases square : IsSquare (f.eval x)
    · have chi := (quadraticChar_one_iff_isSquare zero).mpr square
      have j : J.eval x = 2 := by rw [euler,chi,Int.cast_one]; norm_num
      have no : ¬ N.IsRoot x := by
        change N.eval x ≠ 0
        rw [value,j]
        exact mul_ne_zero zero (pow_ne_zero 2 two)
      rw [rootMultiplicity_eq_zero no]
      rw [chi] at sqrtCount
      omega
    · have chi := quadraticChar_neg_one_iff_not_isSquare.mpr square
      have j : J.eval x = 0 := by simpa [chi] using euler
      have root : N.IsRoot x := by simp [IsRoot,value,j]
      have dr : N.derivative.IsRoot x := by simp [IsRoot,diff,j]
      have double := (one_lt_rootMultiplicity_iff_isRoot non).mpr ⟨root,dr⟩
      rw [chi] at sqrtCount
      omega

/-- The Kummer-line rational function of one minus Frobenius has
degree equal to the number of points of the projective elliptic curve. -/
theorem oneSub_degree (a b c : k) [(curve a b c).IsElliptic] (odd : ringChar k ≠ 2) :
    let r := oneSubX a b c
    max r.num.natDegree r.denom.natDegree = (curve a b c).pointCount := by
  let r := oneSubX a b c
  let H := finiteFieldPolynomial k
  let N := numerator a b c
  change max r.num.natDegree r.denom.natDegree = _
  have hn : N ≠ 0 := fun h ↦ by
    have d := numerator_degree a b c odd
    change N.natDegree = _ at d
    rw [h,natDegree_zero] at d
    omega
  have one : r.intDegree = 1 := by
    change (algebraMap k[X] (RatFunc k) N / algebraMap k[X] (RatFunc k) (H^2)).intDegree = 1
    rw [RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero hn) (RatFunc.algebraMap_ne_zero (pow_ne_zero 2 h_ne)),
      RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial,natDegree_pow,numerator_degree a b c odd,finiteFieldPolynomial,
      natDegree_X_pow_sub_X Fintype.one_lt_card]
    omega
  change (r.num.natDegree:ℤ) - r.denom.natDegree = 1 at one
  have split : r.denom.Splits := (h_splits.pow 2).of_dvd (pow_ne_zero 2 h_ne) (RatFunc.denom_div_dvd N (H^2))
  have den : r.denom.natDegree = ∑ x : k, {y : k | y^2 = (cubic a b c).eval x}.toFinset.card := by
    rw [split.natDegree_eq_card_roots,← Multiset.sum_count_eq_card (s:=Finset.univ) (m:=r.denom.roots) (by simp)]
    exact Finset.sum_congr rfl fun i _ ↦ (count_roots r.denom).trans (affine_poles a b c odd i)
  let T (x : k) := {y : k // y^2 = (cubic a b c).eval x}
  let e : affinePoints a b c 1 ≃ Σ x : k, T x :=
    { toFun P := ⟨P.val.1,⟨P.val.2,by simpa [cubic,rhs] using P.property⟩⟩
      invFun P := ⟨(P.1,P.2.val),by simpa [cubic,rhs] using P.2.property⟩
      left_inv _ := rfl, right_inv _ := rfl }
  have affine : Nat.card (affinePoints a b c 1) = r.denom.natDegree := by
    rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_sigma,den]
    exact Finset.sum_congr rfl fun x _ ↦ by simp [T,Fintype.card_subtype]
  rw [EllipticQuadraticPointCount.pointCount,affine]
  omega

/-- On the complement of `x^q=x` in every field extension, the rational
function is the x-coordinate of the actual group difference P−Fr(P). -/
theorem oneSub_xCoord {K : Type} [Field K] [DecidableEq K] [Algebra k K]
    (a b c : k) (odd : ringChar k ≠ 2) {x y : K}
    (P : ((curve a b c)⁄K).toAffine.Nonsingular x y) (distinct : x^(Fintype.card k) ≠ x) :
    let Q := Affine.Point.some x y P
    Affine.Point.xCoord (Q - Affine.Point.map (W':=curve a b c) (FiniteField.frobeniusAlgHom k K) Q) =
      (numerator a b c).eval₂ (algebraMap k K) x / ((finiteFieldPolynomial k).eval₂ (algebraMap k K) x)^2 := by
  let q := Fintype.card k
  let m := q/2
  let φ := algebraMap k K
  let f := (cubic a b c).eval₂ φ x
  have parity : q%2=1 := FiniteField.odd_card_of_char_ne_two odd
  have yy : y^2 = f := by
    simpa [f,EllipticHalving.cubic_map_eval,rhs,φ,curve,WeierstrassCurve.baseChange,
      WeierstrassCurve.map] using (Affine.equation_iff x y).mp P.1
  have yq : y^q = y*f^m := by
    rw [←yy,←pow_mul,←pow_succ']
    congr 1
    dsimp only [m]
    omega
  have num : (numerator a b c).eval₂ φ x = f*(f^m+1)^2-(φ a+x+x^q)*(x^q-x)^2 := by
    simp [numerator,finiteFieldPolynomial,f,m,q,Polynomial.eval₂_pow]
  have den : (finiteFieldPolynomial k).eval₂ φ x = x^q-x := by simp [finiteFieldPolynomial,q]
  have ny : (y+y^q)^2 = f*(f^m+1)^2 := by
    rw [yq,show y+y*f^m=y*(f^m+1) by ring,mul_pow,yy]
  dsimp only
  rw [sub_eq_add_neg,Affine.Point.map_some,Affine.Point.neg_some]
  simp only [FiniteField.coe_frobeniusAlgHom]
  rw [Affine.Point.add_of_X_ne distinct.symm,Affine.Point.xCoord_some,Affine.addX,Affine.slope_of_X_ne distinct.symm]
  simp only [Affine.negY,curve,WeierstrassCurve.baseChange,WeierstrassCurve.map,map_zero,zero_mul,add_zero,
    sub_zero,sub_neg_eq_add]
  change ((y+y^q)/(x-x^q))^2-φ a-x-x^q=(numerator a b c).eval₂ φ x/((finiteFieldPolynomial k).eval₂ φ x)^2
  rw [div_pow,ny,sub_sq_comm x, num,den]
  rw [sub_div,mul_div_cancel_right₀ _ (pow_ne_zero 2 (sub_ne_zero.mpr distinct))]
  ring

end DimensionGrowth.EllipticKummerFrobenius
