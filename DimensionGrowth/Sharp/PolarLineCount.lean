/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.ProductCost
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.FixedDegreeDimensionGrowth
import Mathlib.Tactic

/-! For quartics we need a saving slightly larger than 2/5 on the
line height count. The exponents 1/100 and 9/50 suffice. -/
@[expose] public noncomputable section
open Module
open scoped Classical
namespace DimensionGrowth
open SharpQuartic

def Claim.quarticPolarLineCount : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (r : ℕ), 2 ≤ r →
    ∃ E ≥ (2:ℝ), ∃ C > (0:ℝ), ∀ F : Poly K (r+3), geoForm 4 F →
      (∀ v ∈ vertex F, v = 0) → ∀ B D : ℝ, 1 ≤ D → E^2*D ≤ B →
        CardBound {U | cleanLine F B U ∧ planeHeight U ≤ D} (C*D^((r:ℝ)+119/200))

theorem Result.quarticPolarLineCount : Claim.quarticPolarLineCount := by
  intro K _ _ r hr
  let p := (r:ℝ)+9/50
  let q := (r:ℝ)+101/100
  have hp : 0 < p := by dsimp [p]; positivity
  have pq : p < q := by dsimp [p,q]; linarith
  obtain ⟨c,hc,combine⟩ := productCost (α:=Point K (r+3)) (β:=Submodule K (Vec K (r+3))) p q hp pq
  obtain ⟨A,ha,first⟩ := fixedHigherDegreeHypersurfaceBounds_proved K (r+1) 4 (by omega) le_rfl (1/100) (by norm_num)
  obtain ⟨M,hm,second⟩ := alongBound K r hr
  obtain ⟨E,he,span⟩ := generators K (r+3)
  have ep : 0 < E := by linarith
  refine ⟨E,he,c*A*M*E^(p+q),by positivity,?_⟩
  intro F geo nv B D hd bd
  have dp := zero_lt_one.trans_le hd
  let X := E*Real.sqrt D
  have hx : 2 ≤ X := he.trans (le_mul_of_one_le_right ep.le (Real.one_le_sqrt.mpr hd))
  have xp : 0 < X := by linarith
  let Y (x : Point K (r+3)) := X^2/x.mulHeight
  let f (x : Point K (r+3)) := through x '' atHeight (along F (Y x) x.rep) (Y x)
  have full (R : ℝ) (hR : 2 ≤ R) :
      CardBound (atHeight (hypersurface F) R) (A*R^q) := by
    rw [show q = (↑(r+1:ℕ):ℝ)+1/100 by unfold q; push_cast; ring]
    exact first F geo R hR
  have ylow (x : Point K (r+3)) (hx' : x.mulHeight ≤ X) : 2 ≤ Y x := by
    refine hx.trans ((le_div_iff₀ x.mulHeight_pos).mpr ?_)
    exact (mul_le_mul_of_nonneg_left hx' xp.le).trans_eq (sq X).symm
  have yhigh (x : Point K (r+3)) : Y x ≤ B := by
    refine (div_le_self (sq_nonneg X) (Projectivization.one_le_mulHeight _)).trans ?_
    rw [show X = E*Real.sqrt D from rfl,mul_pow,Real.sq_sqrt dp.le]
    exact bd
  have each (x : Point K (r+3)) (_ : x ∈ hypersurface F) (lo : x.mulHeight ≤ X) :
      CardBound (f x) (M*(Y x)^p) := by
    have outside : x.rep ∉ vertex F := fun h ↦ x.rep_ne_zero (nv _ h)
    obtain ⟨finite,cost⟩ := second F geo _ outside (Y x) (ylow x lo)
    exact ⟨finite.image _,(Nat.cast_le.mpr (Set.ncard_image_le finite)).trans cost⟩
  have all := combine A M ha hm Projectivization.mulHeight Projectivization.one_le_mulHeight
    (hypersurface F) X hx full f each
  refine (all.subset ?_).weaken (le_of_eq ?_)
  · rintro U ⟨clean,small⟩
    obtain ⟨x,y,mx,my,base,low,upper⟩ := span D hd U clean.1.1 small
    have clean' : cleanLine F (Y x) U := ⟨clean.1,fun W mem h ↦ clean.2 _ mem (h.trans (yhigh x))⟩
    exact ⟨x,clean.1.2 x.rep mx,low,y,⟨⟨U,clean',mx,my⟩,upper⟩,base⟩
  · dsimp only [X]
    rw [Real.mul_rpow ep.le (by positivity),Real.sqrt_eq_rpow,←Real.rpow_mul dp.le,←mul_assoc]
    rw [show 1/2*(p+q) = (r:ℝ)+119/200 by unfold p q; ring]

end DimensionGrowth
