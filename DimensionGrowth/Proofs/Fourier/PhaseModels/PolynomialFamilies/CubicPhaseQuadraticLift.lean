/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.CubicPhaseCoordinates
public import DimensionGrowth.Proofs.ExponentialSums.KloostermanSums.KloostermanQuadraticLift
import Mathlib.Tactic

/-! Over an odd finite field the quadratic lift of a cubic additive
sum, added to the square of the original sum, has absolute value 2q.
Split and nonsplit trace fibres together produce an unrestricted linear
character sum in the squared half-difference. -/

public noncomputable section
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k] [Fintype k]

private def traceCubic (ψ : AddChar k ℂ) (a b c d t v : k) :=
  ψ (2*cubicValue a b c d t + (6*a*t+2*b)*v)

private theorem cubic_squarePairs (ψ : AddChar k ℂ) (a b c d : k) (two : (2:k)≠0) :
    (cubicCharacterSum ψ a b c d)^2 = ∑ t : k, ∑ r : k, traceCubic ψ a b c d t (r^2) := by
  let h (x : k) := ψ (cubicValue a b c d x)
  let g (w : k×k) := h w.1*h w.2
  have prod : (cubicCharacterSum ψ a b c d)^2 = ∑ w : k×k, g w := by
    simp only [cubicCharacterSum,sq,g,h,Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_comm
  rw [prod,←Equiv.sum_comp (sumDifferenceEquiv two) g,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro r _
  change ψ (cubicValue a b c d (t+r))*ψ (cubicValue a b c d (t-r))=_
  rw [←AddChar.map_add_eq_mul]
  apply congrArg ψ
  dsimp [cubicValue]
  ring

private theorem cubic_extensionPairs (ψ : AddChar k ℂ) (a b c d τ : k)
    [Fact (¬ IsSquare τ)] [Fintype (QuadraticAlgebra k τ 0)] :
    let m := algebraMap k (QuadraticAlgebra k τ 0)
    cubicCharacterSum (doubleRealChar ψ) (m a) (m b) (m c) (m d) =
      ∑ t : k, ∑ r : k, traceCubic ψ a b c d t (τ*r^2) := by
  intro m
  rw [cubicCharacterSum,←Equiv.sum_comp (QuadraticAlgebra.equivProd τ 0).symm,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro r _
  change ψ (2*(cubicValue (m a) (m b) (m c) (m d) (⟨t,r⟩ : QuadraticAlgebra k τ 0)).re) = _
  apply congrArg ψ
  dsimp only [cubicValue,m]
  simp only [pow_succ,pow_zero,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one,QuadraticAlgebra.re_add,QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul,QuadraticAlgebra.algebraMap_eq,QuadraticAlgebra.re_C,QuadraticAlgebra.im_C,
    zero_mul,mul_zero,add_zero]
  ring

/-- For any nontrivial additive character, a cubic with nonzero leading
coefficient lifts to a cubic with nonzero leading coefficient on a
field of size q² in the same characteristic. -/
theorem cubicCharacterSum_quadraticLift (k : Type) [Field k] [Fintype k]
    (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) (three : (3:k)≠0) (a b c d : k) (na : a≠0) :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (ψ' : AddChar E ℂ) (a' b' c' d' : E),
      ringChar E=ringChar k ∧ Fintype.card E=(Fintype.card k)^2 ∧ ψ'≠1 ∧ a'≠0 ∧
      ‖cubicCharacterSum ψ' a' b' c' d'+(cubicCharacterSum ψ a b c d)^2‖=2*(Fintype.card k : ℝ) := by
  obtain ⟨τ,ns⟩ := FiniteField.exists_nonsquare (F:=k) odd
  let _ : Fact (¬IsSquare τ) := ⟨ns⟩
  let E := QuadraticAlgebra k τ 0
  let e := QuadraticAlgebra.equivProd τ 0
  let _ : Fintype E := Fintype.ofEquiv (k×k) e.symm
  let m := algebraMap k E
  have two := Ring.two_ne_zero odd
  have nt' : doubleRealChar (τ:=τ) ψ≠1 := by
    intro he
    apply nt
    ext x
    have val := DFunLike.congr_fun he (⟨x/2,0⟩ : E)
    change ψ (2*(x/2))=1 at val
    rwa [show 2*(x/2)=x by field_simp] at val
  refine ⟨E,inferInstance,inferInstance,doubleRealChar ψ,m a,m b,m c,m d,(Algebra.ringChar_eq k E).symm,
    by rw [Fintype.card_congr e,Fintype.card_prod,sq], nt',m.injective.ne na,?_⟩
  rw [cubic_extensionPairs,cubic_squarePairs ψ a b c d two,←Finset.sum_add_distrib]
  have six : (6:k)*a≠0 := by rw [show (6:k)=2*3 by norm_num]; exact mul_ne_zero (mul_ne_zero two three) na
  let centre := -(2*b)/(6*a)
  have coef (t : k) : 6*a*t+2*b=0 ↔ t=centre := by
    rw [show t=centre ↔ t*(6*a)=-(2*b) from eq_div_iff six]
    constructor <;> intro h <;> linear_combination h
  have row (t : k) : (∑ v : k, traceCubic ψ a b c d t v)=
      if t=centre then ψ (2*cubicValue a b c d t)*(Fintype.card k:ℂ) else 0 := by
    simp only [traceCubic,AddChar.map_add_eq_mul,←Finset.mul_sum]
    have orth := AddChar.sum_mulShift (6*a*t+2*b) (AddChar.IsPrimitive.of_ne_one nt)
    simp only [Nat.cast_ite,Nat.cast_zero,coef] at orth
    rw [show (∑ v : k, ψ ((6*a*t+2*b)*v))=_ from (by simpa only [mul_comm (6*a*t+2*b)] using orth)]
    split_ifs <;> simp
  have combined : (∑ t : k, ((∑ r : k, traceCubic ψ a b c d t (τ*r^2))+
      ∑ r : k, traceCubic ψ a b c d t (r^2))) = 2*∑ t : k, ∑ v : k, traceCubic ψ a b c d t v := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ squareAndNonsquare_sum odd τ ns _
  rw [combined]
  simp only [row,Finset.sum_ite_eq',Finset.mem_univ,ite_true,norm_mul,
    AddChar.norm_apply,Complex.norm_natCast,one_mul]
  norm_num

end DimensionGrowth
