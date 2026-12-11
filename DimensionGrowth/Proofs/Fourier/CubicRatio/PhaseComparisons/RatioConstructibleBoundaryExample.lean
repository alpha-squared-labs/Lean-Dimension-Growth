/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointOrthogonalityIncidenceCanonicalLayersExample
public import DimensionGrowth.Statements.Polars
import Mathlib.Algebra.MvPolynomial.Funext

/-! A constructible one-parameter phase for which the canonical cut of
the ratio source differs from the cut of its exceptional fibre. -/
@[expose] public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth.RatioBoundaryExample
variable {K : Type} [Field K]

def den (r : K) := r*(1-r)

/-- In ratio coordinates the auxiliary fourth coordinate is zero on the
first chart. At `r(1-r)=-2` the whole affine fibre is retained. -/
def total : Set (Vec K 4) :=
  {z | z 3=0 ∧ den (z 2)≠0 ∧ (z 0≠0 ∨ den (z 2) = -2)}

/-- The exceptional fibre is the whole plane, with no residual boundary. -/
def family (k : Type) [Field k] : Phase k 1 2 where
  domain t := {x | t 0 ≠ 0 ∧ (x 0≠0 ∨ t 0=1)}
  value t x := x 0 + ((t 0)⁻¹-1)*x 1

theorem exceptionalFibre (k : Type) [Field k] :
    (family k).domain ![1]=Set.univ ∧ ∀ x, (family k).value ![1] x=x 0 := by
  constructor
  · ext; simp [family]
  · intro x; simp [family]

/-- The first original ratio chart at U=−2 and κ=1 has this precise
constructible domain and a polynomial representative on its closure. -/
theorem actualRatio (k : Type) [Field k] (two : (2:Alg k)≠0) :
    (ratioPullback (family k) (-2) 1 false).domain 0 = total ∧
      ∀ z ∈ total, (ratioPullback (family k) (-2) 1 false).value 0 z =
        z 0 + ((den (z 2))/(-2)-1)*z 1-z 2 := by
  constructor
  · ext z
    change (den (z 2)≠0 ∧ z 3=0 ∧ -2 / den (z 2) ≠ 0 ∧
      (z 0≠0 ∨ -2 / den (z 2) = 1)) ↔ z ∈ total
    by_cases h : den (z 2)=0
    · simp [h,total]
    · simp [h,total,div_eq_iff h,two,eq_comm (a:=(-2:Alg k))]
  · intro z hz
    change z 0 + ((-2/den (z 2))⁻¹-1) * z 1-1*z 2=_
    rw [inv_div,one_mul]

private theorem lineClosure [Infinite K] (T : Set (Vec K 4)) (z : Vec (Poly K 1) 4)
    (e : Poly K 1) (ne : e≠0) (p : K)
    (inside : ∀ w : K, eval (fun _ ↦ w) e ≠ 0 → (fun i ↦ aeval (fun _ : Fin 1 ↦ w) (z i)) ∈ T) :
    (fun i ↦ aeval (fun _ : Fin 1 ↦ p) (z i)) ∈ zeroLocus K (vanishingIdeal K T) := by
  intro f hf
  let Q := aeval z f
  have test : e * Q=0 := MvPolynomial.funext fun w ↦ by
    simp only [map_zero,map_mul]
    by_cases van : eval w e=0
    · rw [van,zero_mul]
    · apply mul_eq_zero_of_right
      change aeval w (aeval z f)=0
      rw [comp_aeval_apply]
      apply hf
      have hw : w=(fun _ ↦ w 0) := funext fun i ↦ congrArg w (Subsingleton.elim i 0)
      rw [hw] at van ⊢
      exact inside _ van
  rw [←comp_aeval_apply]
  exact (congrArg (aeval (fun _ : Fin 1 ↦ p)) ((mul_eq_zero.mp test).resolve_left ne)).trans (map_zero _)

variable [Infinite K]
local notation "cl" T:arg => zeroLocus K (vanishingIdeal K T)

private theorem zeroAxisClosure (y r : K) (hr : den r ≠ 0) : ![0,y,r,0] ∈ cl (total (K:=K)) := by
  let p : Vec (Poly K 1) 4 := ![X 0,C y,C r,0]
  have pt (a : K) : (fun j ↦ aeval (fun _ : Fin 1 ↦ a) (p j))=![a,y,r,0] := by
    funext j; fin_cases j <;> simp [p]
  rw [←pt 0]
  apply lineClosure _ p (X 0) (X_ne_zero _) 0
  intro a ha
  rw [pt]
  exact ⟨rfl,hr,Or.inl (by simpa using ha)⟩

/-- The total canonical support has the entire y-line of a retained
exceptional ratio point in its second layer. Its phase there is constant. -/
theorem exceptionalLine_remainder (two : (2:K)≠0) (y r : K) (val : den r = -2) :
    (![0,y,r,0] : Vec K 4) ∈ Deligne.supportRemainder total := by
  refine ⟨⟨rfl,by change den r ≠ 0; rw [val]; exact neg_ne_zero.mpr two,Or.inr val⟩,?_⟩
  let p : Vec (Poly K 1) 4 := ![0,C y,X 0,0]
  let d : Poly K 1 := X 0*(1-X 0)
  let e : Poly K 1 := d*(d+2)
  have nonempty : e≠0 := by
    apply mul_ne_zero
    · exact mul_ne_zero (X_ne_zero _) (by
        intro h
        have bad := congrArg (eval (fun _ ↦ (0:K))) h
        simp at bad)
    · intro h
      have bad := congrArg (eval (fun _ ↦ (0:K))) h
      exact two (by simpa only [d,map_add,map_mul,eval_X,map_sub,map_one,map_ofNat,map_zero,zero_mul,zero_add] using bad)
  have pt (a : K) : (fun j ↦ aeval (fun _ : Fin 1 ↦ a) (p j))=![0,y,a,0] := by
    funext j; fin_cases j <;> simp [p]
  rw [←pt r]
  apply lineClosure _ p e nonempty r
  intro a ha
  rw [pt]
  have h : den a ≠ 0 ∧ den a ≠ -2 := by
    simpa [e,d,den,not_or,add_eq_zero_iff_eq_neg] using ha
  refine ⟨zeroAxisClosure _ _ h.1,?_⟩
  rintro ⟨_,_,a₀|a₁⟩
  · exact a₀ rfl
  · exact h.2 a₁

/-- The second canonical layer is exactly the union of the affine lines
over the roots of r(1−r)=−2. -/
theorem remainder_iff (two : (2:K)≠0) (z : Vec K 4) :
    z ∈ Deligne.supportRemainder total ↔ z 3=0 ∧ z 0=0 ∧ den (z 2) = -2 := by
  constructor
  · rintro ⟨mem,clo⟩
    let P : Poly K 4 := X 0*(X 2*(1-X 2))
    have eq (a : Vec K 4) : aeval a P = a 0*den (a 2) := by simp [P,den]
    have vanish : P ∈ vanishingIdeal K ((cl (total (K:=K))) \ total) := by
      rintro a ⟨ac,am⟩
      have az : a 3=0 := by
        simpa only [aeval_X] using ac (X 3) (fun p hp ↦ (aeval_X p 3).trans hp.1)
      rw [eq,mul_eq_zero]
      by_contra bad
      push Not at bad
      exact am ⟨az,bad.2,Or.inl bad.1⟩
    have zero := clo P vanish
    rw [eq] at zero
    have x := (mul_eq_zero.mp zero).resolve_right mem.2.1
    exact ⟨mem.1,x,mem.2.2.resolve_left (fun nz ↦ nz x)⟩
  · rintro ⟨h₃,h₀,hr⟩
    have e : z=![0,z 1,z 2,0] := by funext i; fin_cases i <;> first | assumption | rfl
    exact e ▸ exceptionalLine_remainder two (z 1) (z 2) hr

/-- Along the retained closed line the original ratio phase is identically
one, whereas its fibre before the change of parameter has phase x. -/
theorem originalExceptionalLine (k : Type) [Field k] (two : (2:Alg k)≠0) (y : Alg k) :
    let T := ratioPullback (family k) (-2) 1 false
    (![0,y,-1,0] : Vec (Alg k) 4) ∈ Deligne.supportRemainder (T.domain 0) ∧
      T.value 0 ![0,y,-1,0]=1 := by
  intro T
  have rem := exceptionalLine_remainder two y (-1) (by unfold den; ring)
  have domain := (actualRatio k two).1
  refine ⟨domain ▸ rem,?_⟩
  have phase := (actualRatio k two).2 _ rem.1
  exact phase.trans (by
    change 0 + (den (-1:Alg k)/(-2) - 1)*y-(-1)=1
    rw [show den (-1:Alg k)= -2 from by unfold den; ring,div_self (neg_ne_zero.mpr two)]
    ring)

end DimensionGrowth.RatioBoundaryExample
