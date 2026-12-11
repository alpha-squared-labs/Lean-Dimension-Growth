/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierTopSupport
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineOrdinaryRulingChart
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! The ordinary ruling of the quadratic surface image in `Claim.finiteFourNormalBase`. On the
chart with normal coordinates (λ,z), the two original scalar equations
give a fourth affine direction. The numerator is nonzero at a zero of
the denominator, including when the mixed linear form vanishes. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.FiniteBaseQuadricRuling
variable {k : Type} [Field k]

def tail (Q : Poly k 2) : Poly k 3 := rename Fin.succ Q

private theorem tail_eval (Q : Poly k 2) (x : Vec k 3) :
    eval x (tail Q)=eval (Fin.tail x) Q := eval_rename ..

def denominator (L Q : Poly k 2) : Poly k 3 :=
  -(X 0*(X 0+1)*tail L+(2*X 0+1)*tail Q)

def numerator (L Q : Poly k 2) (μ Δ : k) : Poly k 3 :=
  (X 0+1)^2*(C μ*(X 0*tail L+tail Q)-C Δ*X 0^2)

/-- Eliminating the first scalar gives a polynomial identity at every
endpoint. The last coefficient is r(λ+1)² from the translated endpoint. -/
theorem scalarEquation (L Q : Poly k 2) (μ Δ : k) (x : Vec k 3) (b r : k)
    (first : b*(x 0)^2+r*(x 0+1)^2= -μ)
    (last : b*(x 0*eval (Fin.tail x) L+eval (Fin.tail x) Q)+
      r*((x 0+1)*eval (Fin.tail x) L+eval (Fin.tail x) Q)= -Δ) :
    r*(x 0+1)^2*eval x (denominator L Q)=eval x (numerator L Q μ Δ) := by
  simp only [denominator,numerator,tail_eval,map_neg,map_add,map_sub,map_mul,map_pow,map_ofNat,
    map_one,eval_X,eval_C]
  linear_combination ((x 0+1)^2*(x 0)^2)*last -
    ((x 0+1)^2*(x 0*eval (Fin.tail x) L+eval (Fin.tail x) Q))*first

/-- A polynomial vanishing on a full-dimensional projection to the
three normal parameters vanishes identically. -/
private theorem projection_vanishing [IsAlgClosed k] {α : Type} (S : Set α) (x : α → Vec k 3)
    (dense : 3≤affineDim (x '' S)) (P : Poly k 3) (van : ∀ a∈S,eval (x a) P=0) : P=0 := by
  by_contra nz
  have cap : dimAtMost (x '' S) 2 := dimAtMost_subset
    (fun _ ⟨a,ha,eq⟩ ↦ eq ▸ van a ha) (hypersurface_dimAtMost nz)
  exact (by decide : ¬(3 : WithBot ℕ∞)≤2) (dense.trans (affineDim_le_of_dimAtMost cap))

/-- The fourth direction holds on any component whose projection to
(λ,z) has full dimension, for the actual b and r on that component.
It suffices that the restricted binary quadratic is nonzero. -/
theorem fourDirections [IsAlgClosed k] [NeZero (2:k)] {α : Type} (S : Set α)
    (x : α → Vec k 3) (b r : α → k) (L Q : Poly k 2)
    (linear : L.IsHomogeneous 1) (quad : Q.IsHomogeneous 2) (nq : Q≠0)
    (μ Δ : k) (diff : Δ≠0) (dense : 3≤affineDim (x '' S))
    (first : ∀ a∈S,b a*(x a 0)^2+r a*(x a 0+1)^2= -μ)
    (last : ∀ a∈S,b a*(x a 0*eval (Fin.tail (x a)) L+eval (Fin.tail (x a)) Q)+
      r a*((x a 0+1)*eval (Fin.tail (x a)) L+eval (Fin.tail (x a)) Q)= -Δ) :
    outputDirections (fun a ↦ ![x a 0,x a 1,x a 2,r a*(x a 0+1)^2]) S=⊤ := by
  let D (a : α) : Vec k 4 := ![x a 0,x a 1,x a 2,r a*(x a 0+1)^2]
  let W := outputDirections D S
  by_contra bad
  obtain ⟨φ,nφ,ker⟩ := W.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr bad)
  obtain ⟨s,hs⟩ : S.Nonempty := by
    by_contra no
    rw [Set.not_nonempty_iff_eq_empty.mp no,Set.image_empty,affineDim,vanishingIdeal_empty,
      ringKrullDim_eq_bot_of_subsingleton] at dense
    exact WithBot.not_coe_le_bot _ dense
  let w := (dotProductEquiv k (Fin 4)).symm φ
  have val (v) : φ v=w ⬝ᵥ v := (DFunLike.congr_fun ((dotProductEquiv k _).apply_symm_apply φ) v).symm
  let t := φ (D s)
  let P : Poly k 3 := C t-(C (w 0)*X 0+C (w 1)*X 1+C (w 2)*X 2)
  have eq (a) (ha : a∈S) : eval (x a) P=w 3*(r a*(x a 0+1)^2) := by
    have zero : φ (D a-D s)=0 := ker (Submodule.subset_span ⟨a,ha,s,hs,rfl⟩)
    have hit : φ (D a)=t := sub_eq_zero.mp ((φ.map_sub ..).symm.trans zero)
    rw [val] at hit
    simp only [D,dotProduct,Fin.sum_univ_four,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three] at hit
    change w 0*x a 0+w 1*x a 1+w 2*x a 2+w 3*(r a*(x a 0+1)^2)=t at hit
    simp only [P,map_sub,map_add,map_mul,eval_C,eval_X]
    linear_combination -hit
  have compat : P*denominator L Q-C (w 3)*numerator L Q μ Δ=0 := by
    apply projection_vanishing S x dense
    intro a ha
    rw [map_sub,map_mul,map_mul,eval_C,eq a ha,mul_assoc,
      scalarEquation L Q μ Δ (x a) (b a) (r a) (first a ha) (last a ha),sub_self]
  have lzero : eval (0 : Vec k 2) L=0 := by simpa using linear.eval_smul (0:k) (0 : Vec k 2)
  have qzero : eval (0 : Vec k 2) Q=0 := by simpa using quad.eval_smul (0:k) (0 : Vec k 2)
  let p : Vec k 3 := ![1,0,0]
  have tailp : Fin.tail p=0 := by funext i;fin_cases i <;> rfl
  have ep := congrArg (eval p) compat
  simp only [denominator,numerator,tail_eval,map_sub,map_add,map_mul,map_neg,map_pow,map_one,map_ofNat,
    eval_C,eval_X,tailp,lzero,qzero,show p 0=1 from rfl,map_zero] at ep
  have w₃ : w 3=0 := by
    have unit : (1:k)+1≠0 := by rw [show (1:k)+1=2 by norm_num];exact NeZero.ne _
    simpa [diff,unit] using ep
  have den : denominator L Q≠0 := by
    intro flat
    apply nq
    apply MvPolynomial.funext
    intro y
    have ev := congrArg (eval (Fin.cons (α:=fun _ : Fin 3 ↦ k) (0:k) y)) flat
    simpa [denominator,tail_eval] using ev
  rw [w₃,map_zero,zero_mul,sub_zero] at compat
  have flat : P=0 := (mul_eq_zero.mp compat).resolve_right den
  have atPoint (y : Vec k 3) : t=w 0*y 0+w 1*y 1+w 2*y 2 :=
    sub_eq_zero.mp (by simpa [P] using congrArg (eval y) flat)
  have tz : t=0 := by simpa using atPoint 0
  apply nφ
  apply LinearMap.ext
  intro v
  have a := atPoint ![v 0,v 1,v 2]
  simp only [tz,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] at a
  rw [val,dotProduct,Fin.sum_univ_four,w₃,zero_mul,add_zero]
  exact a.symm


/-- The parameters at which the two scalar equations are dependent and
compatible lie on a curve. Eliminating λ gives a binary equation with
constant term −Δ², also when the mixed linear form vanishes. -/
theorem dependentParameters_dimension [IsAlgClosed k] [NeZero (2:k)] (L Q : Poly k 2)
    (linear : L.IsHomogeneous 1) (quad : Q.IsHomogeneous 2) (μ Δ : k) (diff : Δ≠0) :
    dimAtMost {x : Vec k 3 | x 0≠0 ∧ x 0+1≠0 ∧ eval x (denominator L Q)=0 ∧
      eval x (numerator L Q μ Δ)=0} 1 := by
  let P : Poly k 2 := (C μ*L)^2+C 4*C Δ*C μ*Q-C Δ^2
  let V := {u : Vec k 2 | eval u P=0}
  have lzero : eval (0 : Vec k 2) L=0 := by simpa using linear.eval_smul (0:k) 0
  have qzero : eval (0 : Vec k 2) Q=0 := by simpa using quad.eval_smul (0:k) 0
  have nz : P≠0 := by
    intro zero
    have ev := congrArg (eval (0 : Vec k 2)) zero
    simp only [P,map_sub,map_add,map_mul,map_pow,eval_C,lzero,qzero,map_zero,mul_zero,zero_pow (by decide : 2≠0),zero_add,zero_sub,neg_eq_zero] at ev
    exact (pow_ne_zero 2 diff) ev
  let G : Fin 3 → Poly k (2+0) := ![(C μ*L-C Δ)*C (2*Δ)⁻¹,X 0,X 1]
  have small : affineDim (parametrizedImage (a:=0) V G)≤1 := by
    have inc := parametrizedImage_dimension (a:=0) V G
    simp only [Nat.cast_zero,add_zero] at inc
    exact inc.trans (affineDim_le_of_dimAtMost (hypersurface_dimAtMost nz))
  apply dimAtMost_of_affineDim_le
  refine (affineDim_mono (T:=parametrizedImage (a:=0) V G) ?_).trans small
  rintro x ⟨nl,plus,den,num⟩
  let l := x 0
  let y := Fin.tail x
  change eval x (denominator L Q)=0 at den
  simp only [denominator,tail_eval,map_neg,map_add,map_mul,map_ofNat,map_one,eval_X] at den
  simp only [numerator,tail_eval,map_mul,map_pow,map_add,map_sub,map_one,eval_X,eval_C] at num
  have nn := (mul_eq_zero.mp num).resolve_left (pow_ne_zero _ plus)
  have key : l^2*(μ*eval y L-(2*l+1)*Δ)=0 := by
    dsimp only [l,y]
    linear_combination (2*x 0+1)*nn + μ*den
  have lval := sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_left (pow_ne_zero _ nl))
  have qval : μ*eval y Q= -Δ*l*(l+1) := by
    change μ*(l*eval y L+eval y Q)-Δ*l^2=0 at nn
    linear_combination nn-l*lval
  have v : y∈V := by
    change eval y P=0
    simp only [P,map_sub,map_add,map_mul,map_pow,eval_C]
    linear_combination (μ*eval y L+(2*l+1)*Δ)*lval + 4*Δ*qval
  refine ⟨y,v,0,?_⟩
  have tailEq : Fin.append y (0 : Vec k 0)=y := by funext i;fin_cases i <;> rfl
  rw [tailEq]
  have lread : (μ*eval y L-Δ)*(2*Δ)⁻¹=l := by
    rw [lval]
    field_simp [diff,NeZero.ne (2:k)]
    ring
  funext i
  fin_cases i
  · simpa [G] using lread
  · exact eval_X ..
  · exact eval_X ..

end DimensionGrowth.FiniteBaseQuadricRuling
