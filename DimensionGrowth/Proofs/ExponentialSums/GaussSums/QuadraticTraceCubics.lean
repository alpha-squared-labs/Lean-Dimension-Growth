/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.PolynomialSums.UnivariateCubicWeil
import Mathlib.Tactic

/-! A binary cubic and its quadratic part which separate on a pair
of conjugate linear coordinates. In the nonsplit case the original
sum is a single cubic sum over the quadratic field. -/

@[expose] public noncomputable section
open scoped Classical
namespace DimensionGrowth

def binaryTraceCubic {k : Type} [Field k] (τ a b u v l m w : k) (z : Vec k 2) : k :=
  a*(z 0)^3+3*b*(z 0)^2*z 1+3*a*τ*z 0*(z 1)^2+b*τ*(z 1)^3+
    u*(z 0)^2+2*v*z 0*z 1+u*τ*(z 1)^2+l*z 0+m*z 1+w

variable {k : Type} [Field k] [Fintype k]

/-- Descent on a nonsplit quadratic pair. The coefficients of xy
and both linear terms are arbitrary. This gives 2q in the original
binary coordinates whenever the cubic part is nonzero. -/
theorem nonsplitTraceCubic_bound (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (p3 : ringChar k≠3) (τ a b u v l m w : k) (ns : ¬IsSquare τ) (top : a≠0 ∨ b≠0) :
    ‖phaseSum ψ Set.univ (binaryTraceCubic τ a b u v l m w)‖≤2*residueSize k := by
  let : Fact (¬IsSquare τ) := ⟨ns⟩
  let E := QuadraticAlgebra k τ 0
  let e : (Vec k 2) ≃ E := (finTwoArrowEquiv k).trans (QuadraticAlgebra.equivProd τ 0).symm
  let : Fintype E := Fintype.ofEquiv _ e
  have two := Ring.two_ne_zero odd
  have unit : τ≠0 := fun h ↦ ns (h ▸ ⟨0,by simp⟩)
  let G (c d : k) : E := ⟨c/2,d/(2*τ)⟩
  have lead : G a b≠0 := by
    intro eq
    rcases top with ha|hb
    · exact ha ((div_eq_zero_iff.mp (congrArg QuadraticAlgebra.re eq)).resolve_right two)
    · exact hb ((div_eq_zero_iff.mp (congrArg QuadraticAlgebra.im eq)).resolve_right (mul_ne_zero two unit))
  have nt' : doubleRealChar (τ:=τ) ψ≠1 := by
    intro he
    apply nt
    ext x
    have val := DFunLike.congr_fun he (⟨x/2,0⟩ : E)
    change ψ (2*(x/2))=1 at val
    rwa [show 2*(x/2)=x by field_simp] at val
  let χ : AddChar E ℂ := doubleRealChar (τ:=τ) ψ
  have eq : phaseSum ψ Set.univ (binaryTraceCubic τ a b u v l m w)=
      cubicCharacterSum χ (G a b) (G u v) (G l m) (G w 0) := by
    simp only [phaseSum,Set.mem_univ,ite_true,cubicCharacterSum]
    apply Fintype.sum_equiv e
    intro z
    change ψ _=ψ (2*(cubicValue (G a b) (G u v) (G l m) (G w 0) (⟨z 0,z 1⟩:E)).re)
    apply congrArg ψ
    dsimp only [binaryTraceCubic,G,cubicValue,E]
    simp only [pow_succ,pow_zero,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,
      QuadraticAlgebra.re_add,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
    field_simp
    ring
  rw [eq]
  have card : Fintype.card E=(Fintype.card k)^2 := by
    simpa only [Fintype.card_fun,Fintype.card_fin] using (Fintype.card_congr e).symm
  have bound := cubicCharacterSum_bound (k:=E) χ nt' ((Algebra.ringChar_eq k E) ▸ p3) (G a b) (G u v) (G l m) (G w 0) lead
  simpa only [residueSize,card,Nat.cast_pow,Real.sqrt_sq (Nat.cast_nonneg _)] using bound

/-- For a split pair of coordinates a nondegenerate cubic gives two
one-variable sums. The condition on the determinant is precisely that
neither of the two leading cubic coefficients vanishes. -/
theorem splitTraceCubic_bound (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    (p3 : ringChar k≠3) (r a b u v l m w : k) (unit : r≠0) (top : (r*a)^2-b^2≠0) :
    ‖phaseSum ψ Set.univ (binaryTraceCubic (r^2) a b u v l m w)‖≤4*residueSize k := by
  have two := Ring.two_ne_zero odd
  let plus (x y : k) := (x+y/r)/2
  let minus (x y : k) := (x-y/r)/2
  have plus_ne : plus a b≠0 := by
    intro eq
    have van : a+b/r=0 := (div_eq_zero_iff.mp eq).resolve_right two
    field_simp at van
    exact top (by linear_combination (a*r-b)*van)
  have minus_ne : minus a b≠0 := by
    intro eq
    have van : a-b/r=0 := (div_eq_zero_iff.mp eq).resolve_right two
    field_simp at van
    exact top (by linear_combination (a*r+b)*van)
  let e : Vec k 2 ≃ k×k :=
    { toFun := fun z ↦ (z 0+r*z 1,z 0-r*z 1)
      invFun := fun z ↦ ![(z.1+z.2)/2,(z.1-z.2)/(2*r)]
      left_inv := by intro z; funext i; fin_cases i <;> simp <;> field_simp <;> ring
      right_inv := by rintro ⟨x,y⟩; apply Prod.ext <;> simp <;> field_simp <;> ring }
  let P := cubicValue (plus a b) (plus u v) (plus l m) w
  let Q := cubicValue (minus a b) (minus u v) (minus l m) 0
  have decomp (z : Vec k 2) : binaryTraceCubic (r^2) a b u v l m w z=P (e z).1+Q (e z).2 := by
    change _=P (z 0+r*z 1)+Q (z 0-r*z 1)
    dsimp only [binaryTraceCubic,P,Q,cubicValue,plus,minus]
    field_simp
    ring
  have eq : phaseSum ψ Set.univ (binaryTraceCubic (r^2) a b u v l m w)=
      (∑ x : k,ψ (P x))*(∑ y : k,ψ (Q y)) := by
    simp only [phaseSum,Set.mem_univ,ite_true,decomp,AddChar.map_add_eq_mul]
    calc
      _ = ∑ z : k×k,ψ (P z.1)*ψ (Q z.2) := e.sum_comp _
      _ = _ := by
        simp only [Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
        exact Finset.sum_comm
  have hP : ‖∑ x : k,ψ (P x)‖≤2*Real.sqrt (residueSize k) := cubicCharacterSum_bound ψ nt p3 _ _ _ _ plus_ne
  have hQ : ‖∑ y : k,ψ (Q y)‖≤2*Real.sqrt (residueSize k) := cubicCharacterSum_bound ψ nt p3 _ _ _ _ minus_ne
  rw [eq,norm_mul]
  exact (mul_le_mul hP hQ (norm_nonneg _) (by positivity)).trans_eq (by
    nlinarith only [Real.sq_sqrt (show 0≤residueSize k from Nat.cast_nonneg _)])

end DimensionGrowth
