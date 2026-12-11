/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.GaussSums.QuadraticTraceCubics
import Mathlib.Tactic

/-! The sharp binary bound for a homogeneous cubic with arbitrary
linear and constant perturbations in odd characteristic prime to three.
A base-field shear diagonalizes the quadratic Hessian. The resulting
two cubic coordinates may be conjugate over the quadratic field. -/

@[expose] public noncomputable section
open scoped Classical
namespace DimensionGrowth

def binaryCubicAffinePhase {k : Type} [Field k] (a b c d l m w : k) (z : Vec k 2) : k :=
  a*(z 0)^3+3*b*(z 0)^2*z 1+3*c*z 0*(z 1)^2+d*(z 1)^3+l*z 0+m*z 1+w

/-- This quantity is the discriminant of the Hessian determinant in
binomial coefficient coordinates, up to a fixed nonzero scalar. -/
def binaryCubicDelta {k : Type} [Field k] (a b c d : k) : k :=
  (a*d-b*c)^2-4*(a*c-b^2)*(b*d-c^2)

variable {k : Type} [Field k]

/-- A vanishing Hessian discriminant gives a common rational zero
of the two divided partials, including the root at infinity. -/
theorem binaryCubicDelta_of_smooth (two : (2:k)≠0) (a b c d : k)
    (smooth : ∀ x y : k,a*x^2+2*b*x*y+c*y^2=0 → b*x^2+2*c*x*y+d*y^2=0 → x=0 ∧ y=0) :
    binaryCubicDelta a b c d≠0 := by
  intro disc
  by_cases na : a=0
  · subst a
    by_cases nb : b=0
    · subst b
      exact one_ne_zero (smooth 1 0 (by ring) (by ring)).1
    have relation : 4*b*d=3*c^2 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 nb)
      dsimp only [binaryCubicDelta] at disc
      linear_combination disc
    apply one_ne_zero (smooth (-(c/(2*b))) 1 ?_ ?_).2
    · field_simp;ring
    · field_simp
      linear_combination relation
  let U := b^2-a*c
  let V := b*c-a*d
  have disc' : V^2-4*U*(c^2-b*d)=0 := by dsimp only [U,V,binaryCubicDelta] at *;linear_combination disc
  by_cases zero : U=0
  · have vzero : V=0 := by simpa [zero] using disc'
    apply one_ne_zero (smooth (-(b/a)) 1 ?_ ?_).2
    · field_simp;dsimp only [U] at zero;linear_combination -zero
    · field_simp;dsimp only [U,V] at zero vzero;linear_combination b*zero-a*vzero
  let r := -V/(2*U)
  have e1 : a*r^2+2*b*r+c=0 := by
    dsimp only [r]
    field_simp
    dsimp only [U,V] at *
    linear_combination a*disc'
  have e2 : d-(3*b+2*a*r)*r^2=0 := by
    dsimp only [r]
    field_simp
    dsimp only [U,V] at *
    linear_combination (a*(b*c-a*d)+b*(b^2-a*c))*disc'
  exact one_ne_zero (smooth r 1 (by linear_combination e1) (by linear_combination 2*r*e1+e2)).2

private theorem changeBinaryPhase [Fintype k] (ψ : AddChar k ℂ) (f g : Vec k 2 → k)
    (e : Vec k 2 ≃ Vec k 2) (change : ∀ z,f (e z)=g z) :
    phaseSum ψ Set.univ f=phaseSum ψ Set.univ g := by
  simp only [phaseSum,Set.mem_univ,ite_true]
  rw [←e.sum_comp (fun z ↦ ψ (f z))]
  exact Finset.sum_congr rfl fun z _ ↦ congrArg ψ (change z)

theorem binaryCubic_discriminant_bound [Fintype k] (ψ : AddChar k ℂ) (nt : ψ≠1)
    (odd : ringChar k≠2) (p3 : ringChar k≠3) (a b c d : k) (disc : binaryCubicDelta a b c d≠0)
    (l m w : k) :
    ‖phaseSum ψ Set.univ (binaryCubicAffinePhase a b c d l m w)‖≤4*residueSize k := by
  let good (A B C D : k) := ∀ L M W : k,
    ‖phaseSum ψ Set.univ (binaryCubicAffinePhase A B C D L M W)‖≤4*residueSize k
  have swap (A B C D : k) (h : good D C B A) : good A B C D := by
    intro L M W
    let e : Vec k 2 ≃ Vec k 2 :=
      { toFun := fun z ↦ ![z 1,z 0], invFun := fun z ↦ ![z 1,z 0]
        left_inv := by intro z;funext i;fin_cases i <;> rfl
        right_inv := by intro z;funext i;fin_cases i <;> rfl }
    have eq (z) : binaryCubicAffinePhase A B C D L M W (e z)=binaryCubicAffinePhase D C B A M L W z := by
      dsimp [e,binaryCubicAffinePhase];ring
    rw [changeBinaryPhase ψ _ _ e eq]
    exact h M L W
  have normal (A B C D : k) (nz : A≠0) (cross : A*D=B*C) (U : A*C-B^2≠0) (V : B*D-C^2≠0) : good A B C D := by
    let τ := C/A
    have cτ : A*τ=C := mul_div_cancel₀ _ nz
    have dτ : B*τ=D := by apply mul_left_cancel₀ nz;linear_combination -(cross)+B*cτ
    have nzτ : τ≠0 := by
      intro z
      rw [z,mul_zero] at cτ dτ
      exact V (by simp [←cτ,←dτ])
    have nonzero : τ*A^2-B^2≠0 := by
      intro h
      exact U (by linear_combination h-A*cτ)
    intro L M W
    have form : binaryCubicAffinePhase A B C D L M W=binaryTraceCubic τ A B 0 0 L M W := by
      funext z
      dsimp only [binaryCubicAffinePhase,binaryTraceCubic]
      linear_combination -3*z 0*(z 1)^2*cτ-(z 1)^3*dτ
    rw [form]
    by_cases sq : IsSquare τ
    · obtain ⟨r,hr⟩ := sq
      have rel : τ=r^2 := hr.trans (pow_two r).symm
      have unit : r≠0 := fun z ↦ nzτ (by simp [rel,z])
      have top : (r*A)^2-B^2≠0 := by simpa only [mul_pow,←rel] using nonzero
      rw [rel]
      exact splitTraceCubic_bound ψ nt odd p3 r A B 0 0 L M W unit top
    · have h := nonsplitTraceCubic_bound ψ nt odd p3 τ A B 0 0 L M W sq (Or.inl nz)
      exact h.trans (by linarith only [show 0≤residueSize k from Nat.cast_nonneg _])
  have regular (A B C D : k) (U : A*C-B^2≠0) (delta : binaryCubicDelta A B C D≠0) : good A B C D := by
    let h := (B*C-A*D)/(2*(A*C-B^2))
    let B' := B+A*h
    let C' := C+2*B*h+A*h^2
    let D' := D+3*C*h+3*B*h^2+A*h^3
    have id : binaryCubicDelta A B' C' D'=binaryCubicDelta A B C D := by dsimp [binaryCubicDelta,B',C',D'];ring
    have cross : A*D'=B'*C' := by
      have diff : h*(2*(A*C-B^2))=B*C-A*D := div_mul_cancel₀ _ (mul_ne_zero (Ring.two_ne_zero odd) U)
      dsimp only [B',C',D']
      linear_combination diff
    have newU : A*C'-B'^2≠0 := by
      intro z
      exact delta (by rw [←id,binaryCubicDelta,cross,sub_self,z];ring)
    have newV : B'*D'-C'^2≠0 := by
      intro z
      exact delta (by rw [←id,binaryCubicDelta,cross,sub_self,z];ring)
    have normalized : good A B' C' D' := by
      by_cases na : A≠0
      · exact normal A B' C' D' na cross newU newV
      · have za := not_ne_iff.mp na
        have nzB : B'≠0 := fun zb ↦ newU (by simp [za,zb])
        have zc : C'=0 := (mul_eq_zero.mp (show B'*C'=0 by simp [←cross,za])).resolve_left nzB
        have nzD : D'≠0 := fun zd ↦ newV (by simp [zc,zd])
        exact swap A B' C' D' (normal D' C' B' A nzD (by linear_combination cross)
          (by simpa only [mul_comm D' B'] using newV) (by simpa only [mul_comm C' A] using newU))
    intro L M W
    let e : Vec k 2 ≃ Vec k 2 :=
      { toFun := fun z ↦ ![z 0+h*z 1,z 1], invFun := fun z ↦ ![z 0-h*z 1,z 1]
        left_inv := by intro z;funext i;fin_cases i <;> simp
        right_inv := by intro z;funext i;fin_cases i <;> simp }
    have eq (z) : binaryCubicAffinePhase A B C D L M W (e z)=binaryCubicAffinePhase A B' C' D' L (M+L*h) W z := by
      dsimp [e,binaryCubicAffinePhase,B',C',D'];ring
    rw [changeBinaryPhase ψ _ _ e eq]
    exact normalized L _ W
  by_cases U : a*c-b^2≠0
  · exact regular a b c d U disc l m w
  by_cases V : b*d-c^2≠0
  · exact swap a b c d (regular d c b a (by simpa only [mul_comm d b] using V)
      (by simpa only [binaryCubicDelta,mul_comm d a,mul_comm c b,mul_comm d b,mul_comm c a,
        mul_assoc, mul_left_comm,mul_comm] using disc)) l m w
  have u := not_ne_iff.mp U
  have v := not_ne_iff.mp V
  have cross : a*d-b*c≠0 := fun z ↦ disc (by simp [binaryCubicDelta,u,z])
  have prod : b*c*(a*d-b*c)=0 := by linear_combination b*d*u+b^2*v
  have bc := (mul_eq_zero.mp prod).resolve_right cross
  have both : b=0 ∧ c=0 := by
    rcases mul_eq_zero.mp bc with hb|hc
    · exact ⟨hb,by simpa [hb] using v⟩
    · exact ⟨by simpa [hc] using u,hc⟩
  obtain ⟨rfl,rfl⟩ := both
  have nonzero : a≠0 ∧ d≠0 := ⟨fun h ↦ cross (by simp [h]),fun h ↦ cross (by simp [h])⟩
  let P := cubicValue a 0 l w
  let Q := cubicValue d 0 m 0
  have terms (z : Vec k 2) : binaryCubicAffinePhase a 0 0 d l m w z=P (z 0)+Q (z 1) := by
    dsimp [binaryCubicAffinePhase,P,Q,cubicValue];ring
  have eq : phaseSum ψ Set.univ (binaryCubicAffinePhase a 0 0 d l m w)=
      (∑ x : k,ψ (P x))*(∑ y : k,ψ (Q y)) := by
    simp only [phaseSum,Set.mem_univ,ite_true,terms,AddChar.map_add_eq_mul]
    calc
      _=∑ z : k×k, ψ (P z.1)*ψ (Q z.2) := (finTwoArrowEquiv k).sum_comp _
      _=_ := by simp only [Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum];exact Finset.sum_comm
  rw [eq,norm_mul]
  have hp : ‖∑ x : k,ψ (P x)‖≤2*Real.sqrt (residueSize k) := cubicCharacterSum_bound ψ nt p3 _ _ _ _ nonzero.1
  have hq : ‖∑ y : k,ψ (Q y)‖≤2*Real.sqrt (residueSize k) := cubicCharacterSum_bound ψ nt p3 _ _ _ _ nonzero.2
  exact (mul_le_mul hp hq (norm_nonneg _) (by positivity)).trans_eq (by nlinarith only [Real.sq_sqrt (show 0≤residueSize k from Nat.cast_nonneg _)])

end DimensionGrowth
