/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularScalarAggregate
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularScalarProjection
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularScalarProjection

/-! Reindex the original two multiplier coordinates by the regular scalar
and barycentric coordinates on the exact nonopposite locus. -/
public noncomputable section
open MvPolynomial Matrix Finset
open scoped Classical
namespace DimensionGrowth.NineRegular
variable {k : Type} [Field k] [Fintype k]

/-- The regular original scalar piece is the unweighted sum of the normalized
one-pair contributions in precisely the two coordinates of the projected strata. -/
theorem regularPairSum (ψ : AddChar k ℂ) (F : Poly k (6+3)) (h w : Vec k (6+3)) :
    let Y := fun z : Vec k (6+3) ↦ back (m:=6) z 0
    scalarPiece ψ F {x | Y x≠0} (fun h x b r ↦ b*r*(b+r)≠0 ∧ Y (x+(r/(b+r)) • h)≠0) h w =
      ∑ s : Vec k 2, if scalarScale s≠0 then nineRegularScalarPair ψ F h w (s 0) (s 1) else 0 := by
  intro Y
  rw [actualSum]
  let f (x : k × k) : Vec k 2 := ![x.1+x.2,x.2/(x.1+x.2)]
  let g (s : Vec k 2) : k × k := ((1-s 1)*s 0,s 1*s 0)
  let good (x : k × k) := x.1*x.2*(x.1+x.2)≠0
  have fromOld (x : k × k) (hx : good x) : scalarScale (f x)≠0 ∧ g (f x)=x := by
    obtain ⟨b,r⟩ := x
    change b*r*(b+r)≠0 at hx
    have ns : b+r≠0 := right_ne_zero_of_mul hx
    have nr : r≠0 := right_ne_zero_of_mul (left_ne_zero_of_mul hx)
    have nb : b≠0 := left_ne_zero_of_mul (left_ne_zero_of_mul hx)
    have eq₁ := div_mul_cancel₀ r ns
    have eq₂ : (1-r/(b+r))*(b+r)=b := by rw [sub_mul,one_mul,eq₁];ring
    refine ⟨?_,Prod.ext eq₂ eq₁⟩
    change (b+r)*(r/(b+r))*(1-r/(b+r))≠0
    exact mul_ne_zero (mul_ne_zero ns (div_ne_zero nr ns)) (left_ne_zero_of_mul (eq₂.trans_ne nb))
  have fromNew (s : Vec k 2) (hs : scalarScale s≠0) : good (g s) ∧ f (g s)=s := by
    have ns : s 0≠0 := left_ne_zero_of_mul (left_ne_zero_of_mul hs)
    have nr : s 1≠0 := right_ne_zero_of_mul (left_ne_zero_of_mul hs)
    have op : 1-s 1≠0 := right_ne_zero_of_mul hs
    have sum : (1-s 1)*s 0+s 1*s 0=s 0 := by ring
    refine ⟨?_,?_⟩
    · change ((1-s 1)*s 0)*(s 1*s 0)*((1-s 1)*s 0+s 1*s 0)≠0
      rw [sum];exact mul_ne_zero (mul_ne_zero (mul_ne_zero op ns) (mul_ne_zero nr ns)) ns
    · funext i
      fin_cases i
      · exact sum
      · change (s 1*s 0)/((1-s 1)*s 0+s 1*s 0)=s 1
        rw [sum,mul_div_cancel_right₀ _ ns]
  trans ∑ x : k × k,if good x then nineRegularScalarPair ψ F h w ((f x) 0) ((f x) 1) else 0
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    rfl
  rw [←Finset.sum_filter,←Finset.sum_filter]
  apply Finset.sum_bij (fun x _ ↦ f x)
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(fromOld x (mem_filter.mp hx).2).1⟩
  · intro x hx y hy eq
    exact (fromOld x (mem_filter.mp hx).2).2.symm.trans ((congrArg g eq).trans (fromOld y (mem_filter.mp hy).2).2)
  · intro s hs
    obtain ⟨ok,eq⟩ := fromNew s (mem_filter.mp hs).2
    exact ⟨g s,mem_filter.mpr ⟨mem_univ _,ok⟩,eq⟩
  · intro x _;rfl

end DimensionGrowth.NineRegular
