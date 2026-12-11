/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryFixedKloosterman
import Mathlib.Tactic.ComputeDegree

/-! The completed fixed sextic trace as the additive Fourier transform
of the rational point counts of an explicit pencil of double covers. -/

@[expose] public noncomputable section
open Polynomial
open scoped Classical
namespace DimensionGrowth

def fixedSquareQuarticValue {R : Type} [CommRing R] (m d e t x : R) : R :=
  x^4+(4*(m+t)-2*e)*x^3+(e^2-2*d-10*m-6*t)*x^2+
    (4*m+2*e*(d+m+t))*x+(d+m+t)^2

theorem fiveTernary_fixedSquareQuartic_discriminant {k : Type} [Field k] (m d e t x : k) :
    (t-fixedSquareKlTwist m d e x)^2-4*fixedSquareKlParameter m d e x=fixedSquareQuarticValue m d e t x := by
  unfold fixedSquareKlTwist fixedSquareKlParameter fixedSquareQuarticValue
  ring

theorem fiveTernary_fixedSquareQuartic_degree {k : Type} [Field k] (m d e t : k) :
    let F := fixedSquareQuarticValue (C m) (C d) (C e) (C t) X
    F.natDegree=4 ∧ F.Monic := by
  intro F
  have deg : F.natDegree≤4 := by dsimp [F,fixedSquareQuarticValue];compute_degree
  have leading : F.coeff 4=1 := by simp only [F,fixedSquareQuarticValue];compute_degree!
  have eq := natDegree_eq_of_le_of_coeff_ne_zero deg (leading ▸ one_ne_zero)
  exact ⟨eq,by rwa [Monic,leadingCoeff,eq]⟩

variable {k : Type} [Field k] [Fintype k]

private theorem affineQuadratic_roots (odd : ringChar k≠2) (r P : k) :
    (∑ z : k,if z^2-r*z+P=0 then (1:ℂ) else 0)=(quadraticChar k (r^2-4*P):ℂ)+1 := by
  have two : (2:k)≠0 := Ring.two_ne_zero odd
  let e : k ≃ k := (Equiv.mulLeft₀ 2 two).trans (Equiv.subRight r)
  have equation (z : k) : z^2-r*z+P=0 ↔ (e z)^2=r^2-4*P := by
    change _ ↔ (2*z-r)^2=_
    constructor
    · intro zero;linear_combination 4*zero
    · intro sq
      have h : (2*2)*(z^2-r*z+P)=0 := by linear_combination sq
      exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero two two)
  simp_rw [equation]
  rw [e.sum_comp (fun z : k ↦ if z^2=r^2-4*P then (1:ℂ) else 0),Finset.sum_boole]
  have count : ((Finset.univ.filter (fun z : k ↦ z^2=r^2-4*P)).card:ℤ)=quadraticChar k (r^2-4*P)+1 := by
    simpa only [Set.toFinset_ofPred] using quadraticChar_card_sqrts odd (r^2-4*P)
  exact_mod_cast count

/-- The Fourier formula holds at P=0 as well. The spurious root
z=0 of the cleared quadratic contributes the sum of a nontrivial character. -/
theorem kloosterman_quadraticFourier (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) (P : k) :
    kloostermanSum ψ 1 P=∑ r : k,ψ r*(quadraticChar k (r^2-4*P):ℂ) := by
  have van : (∑ r : k,ψ r)=0 := AddChar.sum_eq_zero_of_ne_one nt
  have fibre (z : k) : (if z=0 then (0:ℂ) else ψ (z+P/z))=
      ∑ r : k,if z^2-r*z+P=0 then ψ r else 0 := by
    by_cases zero : z=0
    · subst z
      by_cases nz : P=0 <;> simp [nz,van]
    have one (r : k) : z^2-r*z+P=0 ↔ r=z+P/z := by
      constructor
      · intro h
        field_simp
        linear_combination -h
      · rintro rfl
        field_simp
        ring
    simp [zero,one]
  calc
    _ = ∑ z : k,∑ r : k,if z^2-r*z+P=0 then ψ r else 0 := by simp only [kloostermanSum,one_mul,fibre]
    _ = ∑ r : k,ψ r*((quadraticChar k (r^2-4*P):ℂ)+1) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl fun r _ ↦ ?_
      rw [←affineQuadratic_roots odd,Finset.mul_sum]
      apply Finset.sum_congr rfl fun z _ ↦ ?_
      split_ifs <;> simp
    _ = _ := by simp [mul_add,Finset.sum_add_distrib,van]

/-- Exact Fourier transform of the quadratic character sums of the monic
quartics. No count at a singular fibre or root of the sextic is discarded. -/
theorem fiveTernary_fixedSquareQuartic_fourier (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) (m d e : k) :
    (∑ x : k,ψ (fixedSquareKlTwist m d e x)*kloostermanSum ψ 1 (fixedSquareKlParameter m d e x))=
      ∑ t : k,ψ t*(∑ x : k,(quadraticChar k (fixedSquareQuarticValue m d e t x):ℂ)) := by
  let R := fixedSquareKlTwist m d e
  let P := fixedSquareKlParameter m d e
  have shift (x : k) : ψ (R x)*kloostermanSum ψ 1 (P x)=
      ∑ t : k,ψ t*(quadraticChar k (fixedSquareQuarticValue m d e t x):ℂ) := by
    rw [kloosterman_quadraticFourier ψ nt odd,Finset.mul_sum,
      ←(Equiv.subRight (R x)).sum_comp (fun r : k ↦ ψ (R x)*(ψ r*(quadraticChar k (r^2-4*P x):ℂ)))]
    apply Finset.sum_congr rfl fun t _ ↦ ?_
    change ψ (R x)*(ψ (t-R x)*(quadraticChar k ((t-R x)^2-4*P x):ℂ))=_
    rw [←mul_assoc,←AddChar.map_add_eq_mul,add_sub_cancel,show (t-R x)^2-4*P x=fixedSquareQuarticValue m d e t x from
      fiveTernary_fixedSquareQuartic_discriminant _ _ _ _ _]
  change (∑ x : k,ψ (R x)*kloostermanSum ψ 1 (P x))=_
  simp_rw [shift,Finset.mul_sum]
  exact Finset.sum_comm

def fixedSquareQuarticPoints (m d e t : k) : ℕ :=
  (Finset.univ.filter fun u : k×k ↦ u.2^2=fixedSquareQuarticValue m d e t u.1).card

/-- The inner quartic character sum equals the affine fibre count minus
q for every fibre of the explicit pencil. -/
theorem fiveTernary_fixedSquareQuartic_points (odd : ringChar k≠2) (m d e t : k) :
    (∑ x : k,(quadraticChar k (fixedSquareQuarticValue m d e t x):ℂ))=
      (fixedSquareQuarticPoints m d e t:ℂ)-Fintype.card k := by
  let D := fixedSquareQuarticValue m d e t
  have count (x : k) : (∑ z : k,if z^2=D x then (1:ℂ) else 0)=(quadraticChar k (D x):ℂ)+1 := by
    rw [Finset.sum_boole]
    have h : ((Finset.univ.filter (fun z : k ↦ z^2=D x)).card:ℤ)=quadraticChar k (D x)+1 := by
      simpa only [Set.toFinset_ofPred] using quadraticChar_card_sqrts odd (D x)
    exact_mod_cast h
  have fibres : (fixedSquareQuarticPoints m d e t:ℂ)=∑ u : k×k,if u.2^2=D u.1 then (1:ℂ) else 0 := by
    rw [Finset.sum_boole];rfl
  rw [fibres,Fintype.sum_prod_type]
  simp only [count,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,add_sub_cancel_right]
  rfl

/-- Only the additive Fourier transform of affine point counts of this
quartic pencil is needed, uniformly in its three parameters and the field. -/
def FixedSquareQuarticPencilBound : Prop :=
  ∃ (p : ℕ) (A : ℝ),∀ (k : Type) [Field k] [Fintype k],max 3 p<ringChar k →
    ∀ (m d e : k) (ψ : AddChar k ℂ),ψ≠1 →
      ‖∑ t : k,ψ t*((fixedSquareQuarticPoints m d e t:ℂ)-Fintype.card k)‖≤A*residueSize k

theorem fiveTernary_fixedQuarticPencil_iff_fixedKloosterman :
    FixedSquareQuarticPencilBound ↔ FixedSquareKloostermanBound := by
  constructor <;> rintro ⟨p,A,small⟩ <;> refine ⟨p,A,?_⟩ <;> intro k _ _ large m d e ψ nt
  all_goals
    have odd : ringChar k≠2 := by omega
    have eq := fiveTernary_fixedSquareQuartic_fourier ψ nt odd m d e
    simp only [fiveTernary_fixedSquareQuartic_points odd] at eq
  · rw [eq];exact small k large m d e ψ nt
  · rw [←eq];exact small k large m d e ψ nt

section CriticalValues
variable {K : Type} [Field K]

/-- The polynomial of the actual double-cover fibre as a polynomial in x. -/
def fixedSquareQuartic (m d e t : K) : Polynomial K :=
  X^4+C (4*(m+t)-2*e)*X^3+C (e^2-2*d-10*m-6*t)*X^2+
    C (4*m+2*e*(d+m+t))*X+C ((d+m+t)^2)

@[simp] theorem fixedSquareQuartic_eval (m d e t x : K) :
    (fixedSquareQuartic m d e t).eval x=fixedSquareQuarticValue m d e t x := by
  simp [fixedSquareQuartic,fixedSquareQuarticValue]

private def shiftPolynomial (m d e : K) : Polynomial K :=
  C (-m-d)-C e*X+C 3*X^2-C 2*X^3

private theorem quarticPencil_identity (m d e t : K) :
    fixedSquareQuartic m d e t=C t^2-C (2*t)*shiftPolynomial m d e+fixedSquareQuartic m d e 0 := by
  simp only [fixedSquareQuartic,shiftPolynomial,map_add,map_sub,map_mul,map_neg,map_pow,map_zero,
    map_ofNat]
  ring

private def criticalPolynomial (m d e : K) : Polynomial K :=
  let F := fixedSquareQuartic m d e 0
  let R := shiftPolynomial m d e
  F.derivative^2-4*R*R.derivative*F.derivative+4*F*R.derivative^2

private theorem criticalPolynomial_degree [NeZero (2:K)] [NeZero (3:K)] (m d e : K) :
    (criticalPolynomial m d e).natDegree=8 := by
  let A := criticalPolynomial m d e
  have de : A.natDegree≤8 := by
    unfold A criticalPolynomial fixedSquareQuartic shiftPolynomial
    dsimp only
    simp only [derivative_add,derivative_sub,derivative_X_pow,derivative_C_mul_X_pow,
      derivative_C_mul_X,derivative_C,Nat.reduceSub]
    compute_degree
  have leading : A.coeff 8= -(48:K) := by
    unfold A criticalPolynomial fixedSquareQuartic shiftPolynomial
    dsimp only
    simp only [derivative_add,derivative_sub,derivative_X_pow,derivative_C_mul_X_pow,
      derivative_C_mul_X,derivative_C,Nat.reduceSub]
    compute_degree!
  apply natDegree_eq_of_le_of_coeff_ne_zero de
  rw [leading,neg_ne_zero,show (48:K)=2^4*3 by norm_num1]
  exact mul_ne_zero (pow_ne_zero _ (NeZero.ne _)) (NeZero.ne _)

/-- Over any field of characteristic different from two and three,
at most sixteen parameter values can have a repeated rational root.
Taking K algebraically closed gives the geometric bad fibres. -/
theorem fiveTernary_fixedSquareQuartic_badFibres [NeZero (2:K)] [NeZero (3:K)] (m d e : K) :
    ∃ B : Finset K,B.card≤16 ∧ ∀ t : K,t∉B → ∀ x : K,(fixedSquareQuartic m d e t).eval x=0 →
      (fixedSquareQuartic m d e t).derivative.eval x≠0 := by
  let F := fixedSquareQuartic m d e 0
  let R := shiftPolynomial m d e
  let A := criticalPolynomial m d e
  let T (x : K) : Polynomial K := X^2-C (2*R.eval x)*X+C (F.eval x)
  have da : A.natDegree=8 := criticalPolynomial_degree m d e
  have na : A≠0 := fun h ↦ by rw [h,natDegree_zero] at da;contradiction
  have dt (x : K) : (T x).natDegree=2 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero (n:=2)
    · simp only [T];compute_degree
    · have h : (T x).coeff 2=1 := by simp only [T];compute_degree!
      exact h ▸ one_ne_zero
  have nt (x : K) : T x≠0 := fun h ↦ by have d := dt x;rw [h,natDegree_zero] at d;contradiction
  let U := A.roots.toFinset
  let B := U.biUnion fun x ↦ (T x).roots.toFinset
  have cu : U.card≤8 := (Multiset.toFinset_card_le _).trans ((card_roots' _).trans da.le)
  have bound (x : K) : (T x).roots.toFinset.card≤2 :=
    (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (dt x).le)
  refine ⟨B,(Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun x _ ↦ bound x).trans ?_)),?_⟩
  · simpa using Nat.mul_le_mul_right 2 cu
  intro t outside x root multiple
  have eq := quarticPencil_identity m d e t
  have f : t^2-2*t*R.eval x+F.eval x=0 := by
    simpa only [eq,eval_pow,eval_C,eval_add,eval_sub,eval_mul] using root
  have fp : F.derivative.eval x-2*t*R.derivative.eval x=0 := by
    rw [eq] at multiple
    simpa only [derivative_add,derivative_sub,←map_pow,derivative_C,derivative_C_mul,
      eval_add,eval_sub,eval_zero,eval_mul,eval_C,zero_sub,neg_add_eq_sub] using multiple
  apply outside
  apply Finset.mem_biUnion.mpr ⟨x,?_,?_⟩
  · apply Multiset.mem_toFinset.mpr ((mem_roots na).mpr ?_)
    change (criticalPolynomial m d e).eval x=0
    simp only [criticalPolynomial,eval_add,eval_sub,eval_mul,eval_pow,eval_ofNat]
    change (F.derivative.eval x)^2-4*R.eval x*R.derivative.eval x*F.derivative.eval x+
      4*F.eval x*(R.derivative.eval x)^2=0
    linear_combination (F.derivative.eval x+2*R.derivative.eval x*t-4*R.eval x*R.derivative.eval x)*fp+
      4*(R.derivative.eval x)^2*f
  · apply Multiset.mem_toFinset.mpr ((mem_roots (nt x)).mpr ?_)
    simp only [Polynomial.IsRoot,T,eval_add,eval_sub,eval_pow,eval_mul,eval_X,eval_C]
    linear_combination f

end CriticalValues

/-- Geometric squarefreeness of the fixed monic quartic. -/
def fixedSquareQuarticSmooth {K : Type} [Field K] (m d e t : K) : Prop :=
  let φ := algebraMap K (Alg K)
  let F := fixedSquareQuartic (φ m) (φ d) (φ e) (φ t)
  ∀ x : Alg K,F.eval x=0 → F.derivative.eval x≠0

theorem fiveTernary_fixedSquareQuartic_singularCount [NeZero (2:k)] [NeZero (3:k)] (m d e : k) :
    (Finset.univ.filter fun t : k ↦ ¬fixedSquareQuarticSmooth m d e t).card≤16 := by
  let φ := algebraMap k (Alg k)
  let : NeZero (2:Alg k) := ⟨fun h ↦ NeZero.ne (2:k) (φ.injective (by simpa only [map_ofNat,map_zero] using h))⟩
  let : NeZero (3:Alg k) := ⟨fun h ↦ NeZero.ne (3:k) (φ.injective (by simpa only [map_ofNat,map_zero] using h))⟩
  obtain ⟨B,cb,live⟩ := fiveTernary_fixedSquareQuartic_badFibres (φ m) (φ d) (φ e)
  apply (Finset.card_le_card_of_injOn φ (t:=B) ?_ φ.injective.injOn).trans cb
  intro t h
  by_contra outside
  exact (Finset.mem_filter.mp h).2 (live (φ t) outside)

/-- The bad geometric fibres have total contribution at most 16q,
without a nonsingularity hypothesis on any individual exceptional fibre. -/
theorem fiveTernary_fixedSquareQuartic_singularBound [NeZero (2:k)] [NeZero (3:k)]
    (odd : ringChar k≠2) (ψ : AddChar k ℂ) (m d e : k) :
    ‖∑ t : k with ¬fixedSquareQuarticSmooth m d e t,ψ t*((fixedSquareQuarticPoints m d e t:ℂ)-Fintype.card k)‖≤16*residueSize k := by
  let S := Finset.univ.filter fun t : k ↦ ¬fixedSquareQuarticSmooth m d e t
  have cap (z : k) : ‖(quadraticChar k z:ℂ)‖≤1 := by
    rcases quadraticChar_isQuadratic k z with h|h|h <;> rw [h] <;> norm_num
  have fibre (t : k) : ‖ψ t*((fixedSquareQuarticPoints m d e t:ℂ)-Fintype.card k)‖≤residueSize k := by
    rw [←fiveTernary_fixedSquareQuartic_points odd,norm_mul,AddChar.norm_apply,one_mul]
    apply (norm_sum_le ..).trans
    exact (Finset.sum_le_sum (fun x _ ↦ cap (fixedSquareQuarticValue m d e t x))).trans_eq (by simp [residueSize])
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _ ∈ S,residueSize k := Finset.sum_le_sum fun t _ ↦ fibre t
    _ = (S.card:ℝ)*residueSize k := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast fiveTernary_fixedSquareQuartic_singularCount m d e) (Nat.cast_nonneg _)

def SmoothSquareQuarticPencilBound : Prop :=
  ∃ (p : ℕ) (A : ℝ),∀ (k : Type) [Field k] [Fintype k],max 3 p<ringChar k →
    ∀ (m d e : k) (ψ : AddChar k ℂ),ψ≠1 →
      ‖∑ t : k with fixedSquareQuarticSmooth m d e t,ψ t*((fixedSquareQuarticPoints m d e t:ℂ)-Fintype.card k)‖≤A*residueSize k

/-- Only the smooth proper genus-one fibres require a Fourier estimate.
Their affine counts differ from the proper counts by two points at infinity. -/
theorem fiveTernary_fixedSurface_of_smoothQuarticPencil (h : SmoothSquareQuarticPencilBound) :
    UniformFixedSquareSurfaceBound := by
  apply fiveTernary_fixedSurface_of_fixedKloosterman
  apply fiveTernary_fixedQuarticPencil_iff_fixedKloosterman.mp
  obtain ⟨p,A,h⟩ := h
  refine ⟨p,A+16,?_⟩
  intro k _ _ large m d e ψ nt
  have char : 3<ringChar k := lt_of_le_of_lt (le_max_left ..) large
  let : NeZero (2:k) := ⟨Ring.two_ne_zero (by omega)⟩
  let : NeZero (3:k) := ⟨fun z ↦ char.not_ge (Nat.le_of_dvd (by decide) ((ringChar.spec k 3).mp (by simpa using z)))⟩
  let f (t : k) := ψ t*((fixedSquareQuarticPoints m d e t:ℂ)-Fintype.card k)
  rw [←Finset.sum_filter_add_sum_filter_not Finset.univ (fixedSquareQuarticSmooth m d e) f]
  apply (norm_add_le ..).trans
  exact (add_le_add (h k large m d e ψ nt) (fiveTernary_fixedSquareQuartic_singularBound (by omega) ψ m d e)).trans_eq (by ring)

end DimensionGrowth
