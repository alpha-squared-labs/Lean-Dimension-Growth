/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Curves.PublishedCurveInputs
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.LargeDegreeHypersurfaceCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.IndependentCubicSurfaces
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! Reduction of Binyamini–Cluckers–Kato, Theorem 4, to geometrically integral
cubics of dimension at least three and geometrically integral hypersurfaces
of degree at least four up to the polylogarithmic cutoff. -/

@[expose] public noncomputable section
namespace DimensionGrowth

/-- Here n is the dimension of the hypersurface. The constants are
fixed before the degree, the equation and the original height ball. -/
def BCKSmallDegreeGeometricBounds (K : Type) [Field K] [NumberField K]
    (n : ℕ) (C : ℝ) (κ : ℕ) : Prop :=
  ∀ {δ : ℕ} (F : Poly K (n+2)) (B : ℝ), geoForm δ F → 2≤B →
    (4≤δ → (δ:ℝ)≤4*((n:ℝ)+1)*(n+2)*(1+Real.log B)^n →
      CardBound (atHeight (hypersurface F) B) (C*δ^2*B^n*(Real.log (3*B))^κ)) ∧
    (3≤n → δ=3 → CardBound (atHeight (hypersurface F) B)
      (C*B^((n:ℝ)-1+2/Real.sqrt 3)*(Real.log (3*B))^κ))

/-- Combining the three ranges preserves a single implied constant
and a single logarithmic exponent for this dimension. -/
theorem bckHypersurfaceBounds_of_smallDegreeGeometric (K : Type) [Field K] [NumberField K]
    (n : ℕ) (dim : 2≤n) (S : ℝ) (κ : ℕ) (sPos : 0<S)
    (small : BCKSmallDegreeGeometricBounds K n S κ) :
    ∃ C v, 0<C ∧ BCKHypersurfaceBounds K (n+1) C v := by
  let k := (n*(n+2)+1)*(n+3)
  obtain ⟨H,_,high⟩ := largeDegreeHypersurface_count K n (by omega)
  obtain ⟨A,aOne,conjugate⟩ := nongeometricHypersurface_count K n
  obtain ⟨U,uPos,surfaces⟩ := cubicSurfaceHypersurface_count K
  let C := max (9*A) (max H (max S U))
  let v := max k κ
  have hs : S≤C := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hu : U≤C := (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hh : H≤C := (le_max_left ..).trans (le_max_right ..)
  have ha : 9*A≤C := le_max_left ..
  have aPos := zero_le_one.trans aOne
  have cp := sPos.trans_le hs
  refine ⟨C,v,cp,?_⟩
  intro F δ B hom irr bTwo
  have bOne : 1≤B := by linarith
  have bp := zero_le_one.trans bOne
  have lOne : 1≤Real.log (3*B) := (Real.le_log_iff_exp_le (by positivity)).mpr
    (Real.exp_one_lt_three.le.trans (le_mul_of_one_le_right (by norm_num) bOne))
  have logPos := zero_le_one.trans lOne
  have pad {c x : ℝ} {e : ℕ} (cLe : c≤C) (xPos : 0≤x) (eLe : e≤v) :
      c*x*(Real.log (3*B))^e≤C*x*(Real.log (3*B))^v := by
    exact mul_le_mul (mul_le_mul_of_nonneg_right cLe xPos) (pow_le_pow_right₀ lOne eLe)
      (pow_nonneg logPos e) (mul_nonneg cp.le xPos)
  have padDegree {c : ℝ} {e : ℕ} (cLe : c≤C) (eLe : e≤v) :
      c*δ^2*B^n*(Real.log (3*B))^e≤C*δ^2*B^n*(Real.log (3*B))^v := by
    simpa only [mul_assoc] using pad (x:=(δ:ℝ)^2*B^n) cLe (mul_nonneg (sq_nonneg _) (pow_nonneg bp n)) eLe
  have ex : (((n+1:ℕ):ℝ)-2+2/Real.sqrt 3)=(n:ℝ)-1+2/Real.sqrt 3 := by push_cast; ring
  simp only [Nat.add_sub_cancel,ex]
  constructor
  · intro four
    by_cases more : 4*((n:ℝ)+1)*(n+2)*(1+Real.log B)^n<δ
    · exact (high F B hom irr bTwo more).weaken (padDegree hh (le_max_left ..))
    by_cases geom : Irreducible (geometric F)
    · exact ((small F B ⟨hom,geom⟩ bTwo).1 four (le_of_not_gt more)).weaken (padDegree hs (le_max_right ..))
    have cLe := (show A≤9*A by linarith only [aPos]).trans ha
    exact (conjugate F B hom irr geom (by omega) bTwo).weaken
      (by simpa only [pow_zero,mul_one] using padDegree (e:=0) cLe (Nat.zero_le _))
  · rintro rfl
    have root := Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<3)
    have sq := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
    have gain : (1:ℝ)≤2/Real.sqrt 3 := (le_div_iff₀ root).mpr (by nlinarith)
    have p := Real.rpow_le_rpow_of_exponent_le bOne (by linarith only [gain] : (n:ℝ)≤n-1+2/Real.sqrt 3)
    rw [Real.rpow_natCast] at p
    by_cases two : n=2
    · subst n
      apply (surfaces F hom irr B bTwo).weaken
      apply (mul_le_mul_of_nonneg_left p uPos.le).trans
      simpa only [pow_zero,mul_one] using
        pad (x:=B^(((2:ℕ):ℝ)-1+2/Real.sqrt 3)) (e:=0) hu (Real.rpow_nonneg bp _) (Nat.zero_le _)
    by_cases geom : Irreducible (geometric F)
    · exact ((small F B ⟨hom,geom⟩ bTwo).2 (by omega) rfl).weaken
        (pad hs (Real.rpow_nonneg bp _) (le_max_right ..))
    have aLe : A*(3:ℝ)^2*B^n≤(9*A)*B^((n:ℝ)-1+2/Real.sqrt 3) := by
      simpa only [show A*(3:ℝ)^2=9*A from by ring] using
        mul_le_mul_of_nonneg_left p (show 0≤9*A by positivity)
    apply (conjugate F B hom irr geom (by decide) bTwo).weaken
    apply aLe.trans
    simpa only [pow_zero,mul_one] using
      pad (x:=B^((n:ℝ)-1+2/Real.sqrt 3)) (e:=0) ha (Real.rpow_nonneg bp _) (Nat.zero_le _)

/-- For `Claim.publishedCounting` it suffices to treat geometrically
integral cubics of dimension at least three and geometrically integral
hypersurfaces of dimension at least two in the stated range of degrees
from four up to the polylogarithmic threshold. -/
theorem publishedCounting_of_smallDegreeGeometricHypersurfaces
    (remaining : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 2≤n →
      ∃ C κ, 0<C ∧ BCKSmallDegreeGeometricBounds K n C κ) : Claim.publishedCounting := by
  apply publishedCounting_of_higherHypersurfaces
  intro K _ _ N three
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N≠0)
  obtain ⟨S,κ,pos,small⟩ := remaining K n (by omega)
  exact bckHypersurfaceBounds_of_smallDegreeGeometric K n (by omega) S κ pos small

end DimensionGrowth
