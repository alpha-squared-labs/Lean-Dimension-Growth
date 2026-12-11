/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.PolynomialSums.BinaryCubicWeilCoordinates
public import DimensionGrowth.Proofs.WeilTheory.PolynomialSums.BinaryCubicWeilDiscriminant
import all DimensionGrowth.Proofs.WeilTheory.PolynomialSums.BinaryCubicWeilCoordinates
import Mathlib.Tactic

/-! Over odd finite fields of characteristic prime to three, every
smooth binary cubic with no quadratic term has the sharp WEIL1 bound,
with arbitrary constant and linear terms. The same argument covers
every quadratic term in the span of the two partial derivatives of the
homogeneous cubic. Such a term is removed by a base-field translation. -/

public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k]

omit [Fintype k] in
/-- The geometric smoothness test on the original leading form implies
nonvanishing of its binary discriminant over the summation field. -/
theorem binaryCubic_geometricDiscriminant (odd : ringChar k ≠ 2)
    (F : Poly k 2) (deg : F.totalDegree = 3) (smooth : singularCone (atInfinity F) ⊆ {0})
    (a b c d : k) (top : homogeneousComponent 3 F =
      C a*X 0^3 + C (3*b)*X 0^2*X 1 + C (3*c)*X 0*X 1^2 + C d*X 1^3) :
    binaryCubicDelta a b c d ≠ 0 := by
  apply binaryCubicDelta_of_smooth (Ring.two_ne_zero odd)
  intro x y p q
  let z : Vec k 2 := ![x, y]
  let G := homogeneousComponent 3 F
  have value : eval z G = 0 := by
    rw [show G = _ from top]
    simp only [map_add, map_mul, map_pow, eval_C, eval_X]
    change a*x^3 + 3*b*x^2*y + 3*c*x*y^2 + d*y^3 = 0
    linear_combination x*p + y*q
  have gradient (i : Fin 2) : eval z (pderiv i G) = 0 := by
    rw [show G = _ from top]
    fin_cases i
    · change eval z (pderiv 0 _) = 0
      simp [z, pderiv_X]
      linear_combination 3*p
    · change eval z (pderiv 1 _) = 0
      simp [z, pderiv_X]
      linear_combination 3*q
  let ι := algebraMap k (Alg k)
  have geo (P : Poly k 2) : eval (ι ∘ z) (geometric P) = ι (eval z P) := by
    rw [geometric, eval_map, eval₂_comp]
  have origin : ι ∘ z = 0 := smooth (show ι ∘ z ∈ singularCone (atInfinity F) by
    rw [show atInfinity F = geometric G by simp [atInfinity, G, deg]]
    refine ⟨by rw [geo, value, map_zero], fun i ↦ ?_⟩
    change eval (ι ∘ z) (pderiv i (map ι G)) = 0
    rw [pderiv_map, show map ι (pderiv i G) = geometric (pderiv i G) from rfl, geo,
      gradient, map_zero])
  exact ⟨ι.injective (by simpa [z] using congrFun origin 0),
    ι.injective (by simpa [z] using congrFun origin 1)⟩

/-- The original smoothness test suffices whenever the quadratic part
is a directional derivative of the cubic part over k. -/
theorem binaryCubic_odd_polarQuadratic_bound (ψ : AddChar k ℂ) (nt : ψ≠1)
    (odd : ringChar k≠2) (p3 : ringChar k≠3) (F : Poly k 2) (deg : F.totalDegree=3)
    (smooth : singularCone (atInfinity F)⊆{0})
    (quad : ∃ h t : k, homogeneousComponent 2 F=
      C h*pderiv 0 (homogeneousComponent 3 F)+C t*pderiv 1 (homogeneousComponent 3 F)) :
    ‖phaseSum ψ Set.univ (fun x ↦ eval x F)‖≤4*residueSize k := by
  have three : (3:k)≠0 := by
    intro h
    exact p3 ((Nat.dvd_prime_two_le Nat.prime_three (CharP.char_is_prime k (ringChar k)).two_le).mp
      ((CharP.cast_eq_zero_iff k (ringChar k) 3).mp (by exact_mod_cast h)))
  obtain ⟨a,b',c',d,_,_,_,_,_,_,top,_⟩ := binaryCubic_coefficients F deg
  let b := b'/3
  let c := c'/3
  have hb : 3*b=b' := mul_div_cancel₀ _ three
  have hc : 3*c=c' := mul_div_cancel₀ _ three
  let G := homogeneousComponent 3 F
  rw [←hb,←hc] at top
  let g (x y : k) := a*x^3+3*b*x^2*y+3*c*x*y^2+d*y^3
  let p (x y : k) := a*x^2+2*b*x*y+c*y^2
  let q (x y : k) := b*x^2+2*c*x*y+d*y^2
  have gv (z : Vec k 2) : eval z G=g (z 0) (z 1) := by
    rw [show G=_ from top]
    simp [g]
  have g₀ (z : Vec k 2) : eval z (pderiv 0 G)=3*p (z 0) (z 1) := by
    rw [show G=_ from top]
    simp [p,pderiv_X]
    ring
  have g₁ (z : Vec k 2) : eval z (pderiv 1 G)=3*q (z 0) (z 1) := by
    rw [show G=_ from top]
    simp [q,pderiv_X]
    ring
  have delta := binaryCubic_geometricDiscriminant odd F deg smooth a b c d top
  obtain ⟨h,t,quadratic⟩ := quad
  obtain ⟨V,lin⟩ := homogeneous_one (homogeneousComponent_mem 1 F)
  let w := F.coeff 0
  have value (z : Vec k 2) : eval z F=g (z 0) (z 1)+3*h*p (z 0) (z 1)+3*t*q (z 0) (z 1)+V 0*z 0+V 1*z 1+w := by
    have full := sum_homogeneousComponent F
    rw [deg] at full
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,homogeneousComponent_zero] at full
    change homogeneousComponent 2 F=C h*pderiv 0 G+C t*pderiv 1 G at quadratic
    conv_lhs => rw [←full,quadratic,lin]
    change eval z (C w+linForm V+(C h*pderiv 0 G+C t*pderiv 1 G)+G)=_
    simp only [map_add,map_mul,eval_C,g₀,g₁,gv,linForm,Fin.sum_univ_two,eval_X]
    ring
  let e := Equiv.addRight (-(![h,t] : Vec k 2))
  let L := V 0-3*p h t
  let M := V 1-3*q h t
  let W := w-V 0*h-V 1*t+2*g h t
  have eq (z : Vec k 2) : eval (e z) F=binaryCubicAffinePhase a b c d L M W z := by
    rw [value]
    change g (z 0 + -h) (z 1 + -t)+3*h*p (z 0 + -h) (z 1 + -t)+3*t*q (z 0 + -h) (z 1 + -t)+
      V 0*(z 0 + -h)+V 1*(z 1 + -t)+w=_
    dsimp only [binaryCubicAffinePhase,L,M,W,p,q,g]
    ring
  have sums : phaseSum ψ Set.univ (fun x ↦ eval x F)=phaseSum ψ Set.univ (binaryCubicAffinePhase a b c d L M W) := by
    simp only [phaseSum,Set.mem_univ,ite_true]
    rw [←Equiv.sum_comp e (fun z ↦ ψ (eval z F))]
    exact Finset.sum_congr rfl (fun z _ ↦ congrArg ψ (eq z))
  rw [sums]
  exact binaryCubic_discriminant_bound ψ nt odd p3 a b c d delta L M W

/-- All smooth homogeneous binary cubic tops with arbitrary linear
and constant perturbations, including cubics with no rational root. -/
theorem binaryCubic_linearPerturbation_bound (ψ : AddChar k ℂ) (nt : ψ≠1)
    (p3 : ringChar k≠3) (F : Poly k 2) (deg : F.totalDegree=3)
    (smooth : singularCone (atInfinity F)⊆{0}) (quad : homogeneousComponent 2 F=0) :
    ‖phaseSum ψ Set.univ (fun x ↦ eval x F)‖≤4*residueSize k := by
  by_cases two : ringChar k=2
  · exact binaryCubic_charTwo_smoothBound ψ nt two F deg smooth
  exact binaryCubic_odd_polarQuadratic_bound ψ nt two p3 F deg smooth ⟨0,0,by simp [quad]⟩

end DimensionGrowth
