/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Algebra.FiniteFields.FrobeniusLinearFixedPoints
public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.CubicPhaseCharacteristicTwo
import all DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.CubicPhaseCharacteristicTwo
import all DimensionGrowth.Proofs.ExponentialSums.GaussSums.QuadraticSums
import Mathlib.Tactic

/-! A genuinely coupled binary cubic in characteristic two. After
one difference the phase is an additive character of a linear form.
The exceptional translations satisfy a Frobenius-linear system of
rank four, even with an arbitrary mixed quadratic term. -/

@[expose] public noncomputable section
open scoped Classical
namespace DimensionGrowth

def binaryCubicValue {R : Type} [CommRing R] (a b c d u m v l s w x y : R) : R :=
  a*x^3+b*x^2*y+c*x*y^2+d*y^3+u*x^2+m*x*y+v*y^2+l*x+s*y+w

variable {k : Type} [Field k] [Fintype k] [CharP k 2]

private theorem binaryFrequency_card (a b c d m ρ : k) (unit : a*d-b*c≠0)
    (r s : Vec k 2 → k) (hr : ∀ t,r t^2=a*t 0+b*t 1) (hs : ∀ t,s t^2=c*t 0+d*t 1) :
    (Finset.univ.filter (fun t : Vec k 2 ↦
      ρ*r t+(a*(t 0)^2+c*(t 1)^2+m*t 1)=0 ∧
      ρ*s t+(b*(t 0)^2+d*(t 1)^2+m*t 0)=0)).card≤16 := by
  let V (i : Fin 4) : Vec k 4 →ₗ[k] k := LinearMap.proj i
  let P := -(ρ^2 • (a • V 0+b • V 1))-m^2 • V 3
  let Q := -(ρ^2 • (c • V 0+d • V 1))-m^2 • V 2
  have det : a^2*d^2-c^2*b^2≠0 := by
    have same : (a*d-b*c)^2=a^2*d^2-c^2*b^2 := by
      rw [CharTwo.sub_eq_add,add_pow_char,CharTwo.sub_eq_add]
      ring
    rw [←same]
    exact pow_ne_zero _ unit
  apply charTwo_binaryFourthSystem_card (a^2) (c^2) (b^2) (d^2) det P Q
  intro t ht
  obtain ⟨p,q⟩ := (Finset.mem_filter.mp ht).2
  have p' := congrArg (·^2) p
  have q' := congrArg (·^2) q
  simp only [add_pow_char,mul_pow,hr,hs,zero_pow (by decide : 2≠0)] at p' q'
  constructor
  · change _=-(ρ^2*(a*t 0+b*t 1))-m^2*(t 1)^2
    linear_combination p'
  · change _=-(ρ^2*(c*t 0+d*t 1))-m^2*(t 0)^2
    linear_combination q'

/-- Every lower coefficient is arbitrary. The determinant of the two
first derivatives of the binary cubic top in the square coordinates
is the only nondegeneracy condition. -/
theorem binaryCubic_charTwo_bound (ψ : AddChar k ℂ) (nt : ψ≠1)
    (a b c d u m v l s w : k) (unit : a*d-b*c≠0) :
    ‖phaseSum ψ Set.univ (fun z : Vec k 2 ↦ binaryCubicValue a b c d u m v l s w (z 0) (z 1))‖≤4*residueSize k := by
  obtain ⟨ρ,character⟩ := squareCharacter ψ nt
  let r (t : Vec k 2) := (frobeniusEquiv k 2).symm (a*t 0+b*t 1)
  let t' (t : Vec k 2) := (frobeniusEquiv k 2).symm (c*t 0+d*t 1)
  have hr (t) : r t^2=a*t 0+b*t 1 := frobeniusEquiv_symm_pow_p ..
  have hs (t) : t' t^2=c*t 0+d*t 1 := frobeniusEquiv_symm_pow_p ..
  let f (z : Vec k 2) := binaryCubicValue a b c d u m v l s w (z 0) (z 1)
  let A (z : Vec k 2) := a*(z 0)^2+c*(z 1)^2+m*z 1
  let B (z : Vec k 2) := b*(z 0)^2+d*(z 1)^2+m*z 0
  let freq (z : Vec k 2) : Vec k 2 := ![ρ*r z+A z,ρ*t' z+B z]
  have diff (t y : Vec k 2) : f (t+y)-f y=(f t-w)+
      ((r t*y 0)^2+(t' t*y 1)^2+A t*y 0+B t*y 1) := by
    simp only [f,binaryCubicValue,Pi.add_apply,pow_succ _ 2,add_pow_char,mul_pow,hr,hs,A,B]
    ring
  have linear (t y : Vec k 2) : dot (freq t) y=ρ*(r t*y 0)+ρ*(t' t*y 1)+A t*y 0+B t*y 1 := by
    simp only [dot,Fin.sum_univ_two,freq,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
    ring
  have phase (t y : Vec k 2) : ψ (f (t+y)-f y)=ψ (f t-w)*ψ (dot (freq t) y) := by
    rw [diff,linear]
    simp only [AddChar.map_add_eq_mul,character]
  have row (t : Vec k 2) : ‖∑ y : Vec k 2,ψ (f (t+y)-f y)‖=
      if freq t=0 then (residueSize k)^2 else 0 := by
    simp_rw [phase]
    rw [←Finset.mul_sum,sum_char_dot ψ nt,norm_mul,AddChar.norm_apply,one_mul]
    split_ifs <;> simp [residueSize]
  have zero (t : Vec k 2) : freq t=0 ↔ ρ*r t+A t=0 ∧ ρ*t' t+B t=0 := by
    constructor
    · intro h
      exact ⟨congrFun h 0,congrFun h 1⟩
    · rintro ⟨h,g⟩
      funext i
      fin_cases i
      · exact h
      · exact g
  have small : (Finset.univ.filter (fun t ↦ freq t=0)).card≤16 := by
    simp only [zero]
    exact binaryFrequency_card a b c d m ρ unit r t' hr hs
  have normSum := norm_sum_le Finset.univ (fun t : Vec k 2 ↦ ∑ y : Vec k 2,ψ (f (t+y)-f y))
  rw [←phase_norm_sq,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] at normSum
  simp_rw [row] at normSum
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at normSum
  have sq : ‖phaseSum ψ Set.univ f‖^2≤16*(residueSize k)^2 :=
    normSum.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast small) (sq_nonneg _))
  change ‖phaseSum ψ Set.univ f‖≤4*residueSize k
  nlinarith only [sq,norm_nonneg (phaseSum ψ Set.univ f),show 0≤residueSize k from Nat.cast_nonneg _]

end DimensionGrowth
