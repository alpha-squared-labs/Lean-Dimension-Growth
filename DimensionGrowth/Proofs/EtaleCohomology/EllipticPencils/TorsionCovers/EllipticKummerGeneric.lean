/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.TorsionCovers.EllipticKummerComposition
import TauCeti.FieldTheory.RatFunc.NumDenom

/-! The rational Kummer degree on the anti-invariant points of a
constant elliptic curve over a quadratic extension of k(t). -/

@[expose] public noncomputable section
open Polynomial WeierstrassCurve
open scoped Classical WeierstrassCurve
open DimensionGrowth.EllipticQuadraticPointCount (curve rhs)
open DimensionGrowth.EllipticHalving (cubic cubic_degree)
open DimensionGrowth.EllipticKummerDegree (xDegree PointCoordinates coordinates_of_rationalX)
namespace DimensionGrowth.EllipticKummerGeneric

variable {k : Type} [Field k]
abbrev F (k : Type) [Field k] := RatFunc k
abbrev K {k : Type} [Field k] (u : F k) := QuadraticAlgebra (F k) u 0

variable (u : F k) [Fact (¬ IsSquare u)] [NeZero (2:F k)]

abbrev polynomialMap : k[X] →+* K u :=
  (algebraMap (F k) (K u)).comp (algebraMap k[X] (F k))

abbrev coefficientMap : k →+* K u := (polynomialMap u).comp Polynomial.C

abbrev constantCurve (W : WeierstrassCurve k) := W.map (coefficientMap u)

def conjugation (W : WeierstrassCurve k) :
    (constantCurve u W).toAffine.Point →+ (constantCurve u W).toAffine.Point :=
  Affine.Point.map (W':=W.map ((algebraMap k[X] (F k)).comp Polynomial.C)) QuadraticAlgebra.starAlgEquiv.toAlgHom

def antiPoints (W : WeierstrassCurve k) : AddSubgroup (constantCurve u W).toAffine.Point :=
  (conjugation u W + AddMonoidHom.id _).ker

omit [NeZero (2:F k)] in
private theorem conjugate_x (W : WeierstrassCurve k) (P : (constantCurve u W).toAffine.Point) :
    (conjugation u W P).xRep 0 = star (P.xRep 0) := by
  cases P with
  | zero =>
    change ((conjugation u W) 0).xRep 0 = star (1:K u)
    rw [map_zero,Affine.Point.xRep_zero]
    simp
  | some x y h => rfl

def rationalX (W : WeierstrassCurve k) (P : antiPoints u W) : F k := (P.val.xRep 0).re

theorem rationalX_eq (W : WeierstrassCurve k) (P : antiPoints u W) :
    algebraMap (F k) (K u) (rationalX u W P) = P.val.xRep 0 := by
  have ch : conjugation u W P.val = -P.val := eq_neg_of_add_eq_zero_left P.property
  have eq := congrArg (fun Q : (constantCurve u W).toAffine.Point ↦ Q.xRep 0) ch
  rw [conjugate_x, Affine.Point.xRep_neg] at eq
  have e := congrArg QuadraticAlgebra.im eq
  let z := P.val.xRep 0
  have anti : -z.im = z.im := e
  have im : z.im = 0 := (mul_eq_zero.mp (show 2*z.im = 0 by linear_combination -anti)).resolve_left (NeZero.ne _)
  apply QuadraticAlgebra.ext
  · rfl
  · exact im.symm

def degree (W : WeierstrassCurve k) (P : antiPoints u W) : ℕ := xDegree (rationalX u W P)

theorem coordinate_exists (W : WeierstrassCurve k) (P : antiPoints u W) :
    Nonempty (PointCoordinates (polynomialMap u) P.val (degree u W P)) :=
  coordinates_of_rationalX _ P.val (rationalX u W P) (rationalX_eq u W P)

/-- Exact for the entire anti-invariant point group, including
constant two-torsion and the identity. -/
theorem parallelogram (W : WeierstrassCurve k) [W.IsElliptic] (P Q : antiPoints u W) :
    degree u W (P+Q) + degree u W (P-Q) = 2*(degree u W P + degree u W Q) :=
  EllipticKummerDegree.parallelogram (polynomialMap u)
    ((algebraMap (F k) _).injective.comp (RatFunc.algebraMap_injective k)) W P.val Q.val
    (coordinate_exists u W P).some (coordinate_exists u W Q).some
    (coordinate_exists u W (P+Q)).some (coordinate_exists u W (P-Q)).some

omit [NeZero (2:F k)] in
theorem degree_neg (W : WeierstrassCurve k) (P : antiPoints u W) :
    degree u W (-P) = degree u W P := by
  change xDegree (((-P.val).xRep 0).re) = xDegree ((P.val.xRep 0).re)
  rw [Affine.Point.xRep_neg]

/-- The degree on each translate of a cyclic subgroup is an exact
quadratic polynomial, including the constant and linear terms. -/
theorem degree_nsmul_add (W : WeierstrassCurve k) [W.IsElliptic] (P Q : antiPoints u W) (n : ℕ) :
    (degree u W (n • P + Q) : ℤ) =
      (n:ℤ)^2 * degree u W P +
      n*((degree u W (P+Q):ℤ) - degree u W P - degree u W Q) + degree u W Q := by
  let U (i : ℕ) := i • P + Q
  let N (R : antiPoints u W) : ℤ := degree u W R
  have recur (i : ℕ) : N (U (i+2)) + N (U i) = 2*(N (U (i+1))+N P) := by
    have hp : U (i+1)+P=U (i+2) := by simp [U,add_nsmul,two_nsmul]; abel
    have hm : U (i+1)-P=U i := by simp [U,add_nsmul]; abel
    have eq := parallelogram u W (U (i+1)) P
    rw [hp,hm] at eq
    dsimp only [N]
    exact_mod_cast eq
  change N (U n) = (n:ℤ)^2*N P+n*(N (P+Q)-N P-N Q)+N Q
  induction n using Nat.twoStepInduction with
  | zero => simp [U]
  | one => simp [U]; ring
  | more n first second =>
    push_cast at second ⊢
    linear_combination recur n - first + 2*second

theorem degree_zsmul_add (W : WeierstrassCurve k) [W.IsElliptic] (P Q : antiPoints u W) (z : ℤ) :
    (degree u W (z • P + Q) : ℤ) =
      z^2 * degree u W P + z*((degree u W (P+Q):ℤ) - degree u W P - degree u W Q) + degree u W Q := by
  cases z with
  | ofNat n => exact degree_nsmul_add u W P Q n
  | negSucc n =>
    let m := n+1
    have hs : (Int.negSucc n) • P = m • (-P) := by simp [m,negSucc_zsmul]
    rw [hs]
    have eq := degree_nsmul_add u W (-P) Q m
    rw [EllipticKummerGeneric.degree_neg] at eq
    have par : (degree u W (P+Q):ℤ)+degree u W (-P+Q)=2*((degree u W P:ℤ)+degree u W Q) := by
      have hh := parallelogram u W Q P
      rw [add_comm Q P,show Q-P=(-P)+Q by abel,add_comm (degree u W Q) (degree u W P)] at hh
      exact_mod_cast hh
    have sign : (Int.negSucc n) = -(m:ℤ) := by simp [m]; omega
    rw [sign]
    linear_combination eq + (m:ℤ)*par

section FiniteBase
variable [Fintype k] (W : WeierstrassCurve k)

def frobeniusPoints : (constantCurve u W).toAffine.Point →+ (constantCurve u W).toAffine.Point :=
  Affine.Point.map (W':=W) (FiniteField.frobeniusAlgHom k (K u))

omit [NeZero (2:F k)] in
private theorem frob_conj (P : (constantCurve u W).toAffine.Point) :
    conjugation u W (frobeniusPoints u W P) = frobeniusPoints u W (conjugation u W P) := by
  cases P with
  | zero =>
    change (conjugation u W) ((frobeniusPoints u W) 0) =
      (frobeniusPoints u W) ((conjugation u W) 0)
    simp
  | some x y h =>
    change Affine.Point.some (star (x^Fintype.card k)) (star (y^Fintype.card k)) _ =
      Affine.Point.some ((star x)^Fintype.card k) ((star y)^Fintype.card k) _
    exact (Affine.Point.some.injEq ..).mpr ⟨star_pow ..,star_pow ..⟩

def frobenius : antiPoints u W →+ antiPoints u W :=
  ((frobeniusPoints u W).comp (antiPoints u W).subtype).codRestrict _ fun P ↦ by
    change conjugation u W (frobeniusPoints u W P.val)+frobeniusPoints u W P.val=0
    rw [frob_conj,←map_add,show conjugation u W P.val+P.val=0 from P.property,map_zero]

theorem rationalX_frobenius (P : antiPoints u W) :
    rationalX u W (frobenius u W P) = (rationalX u W P)^Fintype.card k := by
  apply (algebraMap (F k) (K u)).injective
  rw [rationalX_eq,map_pow,rationalX_eq]
  change (frobeniusPoints u W P.val).xRep 0 = (P.val.xRep 0)^_
  cases P.val with
  | zero =>
    change ((frobeniusPoints u W) 0).xRep 0 = (1:K u)^_
    rw [map_zero,Affine.Point.xRep_zero]
    simp
  | some x y h => rfl

omit [NeZero (2:F k)] [Fintype k] in
private theorem xDegree_pow (x : RatFunc k) (n : ℕ) : xDegree (x^n) = n*xDegree x := by
  obtain ⟨numer,denom⟩ := (RatFunc.num_eq_and_denom_eq_iff_eq_div (x.isCoprime_num_denom.pow)
    (x.monic_denom.pow n)).mpr (show x^n = algebraMap _ _ (x.num^n) / algebraMap _ _ (x.denom^n) by
      rw [map_pow,map_pow,←div_pow,RatFunc.num_div_denom])
  simp only [xDegree,numer,denom,natDegree_pow]
  exact (mul_max_of_nonneg _ _ (Nat.zero_le n)).symm

theorem degree_frobenius (P : antiPoints u W) :
    degree u W (frobenius u W P) = Fintype.card k * degree u W P := by
  rw [degree,rationalX_frobenius,xDegree_pow]
  rfl

open DimensionGrowth.EllipticKummerFrobenius (oneSubX numerator finiteFieldPolynomial)

omit [NeZero (2:F k)] in
private theorem oneSub_coordinate (a b c : k) (odd : ringChar k ≠ 2)
    (P : (constantCurve u (curve a b c)).toAffine.Point)
    (nx : (P.xRep 0)^Fintype.card k ≠ P.xRep 0) :
    (P - frobeniusPoints u (curve a b c) P).xRep 0 =
      (numerator a b c).eval₂ (coefficientMap u) (P.xRep 0) /
        ((finiteFieldPolynomial k).eval₂ (coefficientMap u) (P.xRep 0))^2 := by
  cases P with
  | zero => exact (nx (show (1:K u)^Fintype.card k=1 from one_pow _)).elim
  | some x y h =>
    let P := Affine.Point.some x y h
    let Q := frobeniusPoints u (curve a b c) P
    have nzero : P-Q ≠ 0 := fun zero ↦ nx
      (congrArg (fun R : (constantCurve u (curve a b c)).toAffine.Point ↦ R.xRep 0)
        (sub_eq_zero.mp zero).symm)
    have xeq : (P-Q).xRep 0 = (P-Q).xCoord := by
      generalize hh : P-Q = R at *
      cases R with
      | zero => exact False.elim (nzero rfl)
      | some => simp [Affine.Point.xCoord_some,Affine.Point.xRep_some]
    exact xeq.trans (EllipticKummerFrobenius.oneSub_xCoord a b c odd h nx)

open DimensionGrowth.EllipticKummerComposition (substitute substitute_polynomial degree_substitute
  transcendental_of_degree_pos)

/-- On every anti-invariant point, the endomorphism 1−Fr scales the
projective Kummer degree by its exact arithmetic degree. -/
theorem degree_oneSub_frobenius (a b c : k) [(curve a b c).IsElliptic]
    (odd : ringChar k ≠ 2) (P : antiPoints u (curve a b c)) :
    degree u (curve a b c) (P - frobenius u (curve a b c) P) =
      (curve a b c).pointCount * degree u (curve a b c) P := by
  let W := curve a b c
  let r := rationalX u W P
  let ι := algebraMap (F k) (K u)
  by_cases zero : degree u W P = 0
  · have fr : degree u W (frobenius u W P)=0 := by rw [degree_frobenius,zero,Nat.mul_zero]
    have eq := parallelogram u W P (frobenius u W P)
    rw [zero,fr] at eq
    change degree u W (P-frobenius u W P) = W.pointCount * degree u W P
    rw [zero,Nat.mul_zero]
    omega
  have pos : 0 < xDegree r := Nat.pos_of_ne_zero zero
  let σ := substitute r pos
  have nxr : r^(Fintype.card k) ≠ r := by
    intro eq
    apply transcendental_of_degree_pos pos
    exact ⟨X^(Fintype.card k)-X,X_pow_sub_X_ne_zero Fintype.one_lt_card,by simp [eq]⟩
  have xr : ι r = P.val.xRep 0 := rationalX_eq u W P
  have nx : (P.val.xRep 0)^(Fintype.card k) ≠ P.val.xRep 0 := by
    rw [←xr,←map_pow]
    exact fun h ↦ nxr (ι.injective h)
  have eval (g : k[X]) : g.eval₂ (coefficientMap u) (ι r) = ι (σ (algebraMap k[X] (F k) g)) := by
    rw [show σ (algebraMap k[X] (F k) g) = g.aeval r from substitute_polynomial r pos g,Polynomial.aeval_def]
    have coeff : coefficientMap u = ι.comp (algebraMap k (F k)) := by
      ext c
      · simp [coefficientMap,polynomialMap,ι]
      · rfl
    rw [coeff]
    exact (Polynomial.hom_eval₂ g (algebraMap k (F k)) ι r).symm
  have form : rationalX u W (P-frobenius u W P) = σ (oneSubX a b c) := by
    apply ι.injective
    rw [rationalX_eq]
    refine (oneSub_coordinate u a b c odd P.val nx).trans ?_
    rw [←xr,eval,eval]
    simp [oneSubX]
  change xDegree (rationalX u W (P-frobenius u W P)) = _
  rw [form]
  exact (degree_substitute r pos (oneSubX a b c)).trans
    (congrArg (· * xDegree r) (EllipticKummerFrobenius.oneSub_degree a b c odd))

end FiniteBase

def genericCubic (a b c : k) : F k := algebraMap k[X] (F k) (cubic a b c)

omit [NeZero (2:F k)] in
theorem genericCubic_not_square (a b c : k) : ¬ IsSquare (genericCubic a b c) := by
  rintro ⟨v,eq⟩
  have nz : v ≠ 0 := fun h ↦ RatFunc.algebraMap_ne_zero (cubic_degree a b c).1.ne_zero (eq.trans (by simp [h]))
  have ht : (genericCubic a b c).intDegree = 3 := by
    rw [genericCubic,RatFunc.intDegree_polynomial,(cubic_degree a b c).2]
    norm_num
  rw [eq,RatFunc.intDegree_mul nz nz] at ht
  omega

instance generic_nonsquare (a b c : k) : Fact (¬ IsSquare (genericCubic a b c)) :=
  ⟨genericCubic_not_square a b c⟩

section GenericPoint
variable (a b c : k) [(curve a b c).IsElliptic]
local notation "D" => genericCubic a b c
local notation "ι" => algebraMap (F k) (K D)

omit [NeZero (2:F k)] in
theorem genericNonsingular :
    (constantCurve D (curve a b c)).toAffine.Nonsingular
      (ι RatFunc.X) QuadraticAlgebra.omega := by
  let xx := ι RatFunc.X
  let yy : K D := QuadraticAlgebra.omega
  let W := constantCurve D (curve a b c)
  have square : yy^2 = ι D := by
    rw [pow_two,QuadraticAlgebra.omega_mul_omega_eq_mk]
    rfl
  have eval : (cubic a b c).eval₂ (coefficientMap D) xx = ι D := by
    change _ = (polynomialMap D) (cubic a b c)
    simp [xx,coefficientMap,polynomialMap,cubic]
  have eq : W.toAffine.Equation xx yy := by
    rw [Affine.equation_iff]
    change yy^2+(coefficientMap D) 0*xx*yy+(coefficientMap D) 0*yy =
      xx^3+(coefficientMap D) a*xx^2+(coefficientMap D) b*xx+(coefficientMap D) c
    rw [map_zero,zero_mul,zero_mul,add_zero,add_zero,square,←eval,EllipticHalving.cubic_map_eval]
    rfl
  have : W.IsElliptic := inferInstanceAs ((curve a b c).map (coefficientMap D)).IsElliptic
  exact Affine.equation_iff_nonsingular.mp eq

/-- The generic point (t,√f(t)) lies in the actual anti-invariant point
group, where the group law and the exact degree form are available. -/
def genericPoint : antiPoints D (curve a b c) := by
  let xx := ι RatFunc.X
  let yy : K D := QuadraticAlgebra.omega
  let W := constantCurve D (curve a b c)
  have h : W.toAffine.Nonsingular xx yy := genericNonsingular a b c
  let P := Affine.Point.some xx yy h
  have neg : conjugation D (curve a b c) P = -P := by
    calc
      _ = Affine.Point.some xx (W.toAffine.negY xx yy)
          ((Affine.nonsingular_neg ..).mpr h) := by
        change Affine.Point.some (star xx) (star yy) _ = _
        exact (Affine.Point.some.injEq ..).mpr ⟨by apply QuadraticAlgebra.ext <;> simp [xx],by
          change (star yy) = -yy-(coefficientMap D) 0*xx-(coefficientMap D) 0
          simp [yy,QuadraticAlgebra.ext_iff]⟩
      _ = -P := (Affine.Point.neg_some h).symm
  exact ⟨P,show conjugation D (curve a b c) P+P=0 by rw [neg,neg_add_cancel]⟩

omit [NeZero (2:F k)] in
theorem degree_generic : degree D (curve a b c) (genericPoint a b c) = 1 := by
  change xDegree (RatFunc.X:F k) = 1
  simp [xDegree]

open DimensionGrowth.EllipticKummerFrobenius (oneSubX numerator finiteFieldPolynomial)

/-- The projective x-degree of the actual difference of generic
points is the number of rational points of the original curve. -/
theorem degree_oneSub_generic [Fintype k] (odd : ringChar k ≠ 2) :
    degree D (curve a b c) (genericPoint a b c - frobenius D (curve a b c) (genericPoint a b c)) =
      (curve a b c).pointCount := by
  rw [degree_oneSub_frobenius D a b c odd,degree_generic,Nat.mul_one]

/-- For every integer n, the generic Kummer degree of
[n]−Fr is n²−aₖn+q, where aₖ=q+1−#E(k). -/
theorem degree_zsmul_sub_frobenius [Fintype k] (odd : ringChar k ≠ 2) (n : ℤ) :
    (degree D (curve a b c) (n • genericPoint a b c - frobenius D (curve a b c) (genericPoint a b c)) : ℤ) =
      (n:ℤ)^2 - ((Fintype.card k:ℤ)+1-(curve a b c).pointCount)*n + Fintype.card k := by
  let P := genericPoint a b c
  let π := frobenius D (curve a b c)
  have eq := degree_zsmul_add D (curve a b c) P (-π P) n
  simp only [←sub_eq_add_neg,degree_neg] at eq
  dsimp only [P,π] at eq
  rw [degree_oneSub_generic a b c odd,degree_frobenius,degree_generic,Nat.mul_one] at eq
  push_cast at eq
  linear_combination eq

theorem degree_nsmul_sub_frobenius [Fintype k] (odd : ringChar k ≠ 2) (n : ℕ) :
    (degree D (curve a b c) (n • genericPoint a b c - frobenius D (curve a b c) (genericPoint a b c)) : ℤ) =
      (n:ℤ)^2 - ((Fintype.card k:ℤ)+1-(curve a b c).pointCount)*n + Fintype.card k :=
  degree_zsmul_sub_frobenius a b c odd n

end GenericPoint

end DimensionGrowth.EllipticKummerGeneric
