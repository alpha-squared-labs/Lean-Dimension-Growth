/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Specialization.RelativeHyperplaneTests
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicFrameHeight

/-! Height of the rank-one tensor of first polars on a pair of
ground-field subspaces. The two spaces can coincide. Each participates
only through its own relative Plücker height. -/

public noncomputable section
open Module MvPolynomial NumberField
namespace DimensionGrowth

/-- A nonzero polar of type u(s) w(x)² controls the product of the
heights of its two kernel hyperplanes with multiplicities one and two.
The constant depends only on the ground field and the dimensions. -/
theorem squarePolarFlag_height (K : Type) [Field K] [NumberField K] (n m l : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ (F : Poly K n) (S H : Submodule K (Vec K n)) (u w : Vec K n →ₗ[K] K),
      F.IsHomogeneous 3 → finrank K (coordinateAnnihilator S)=m → finrank K (coordinateAnnihilator H)=l →
      (∃ s∈S, u s≠0) → (∃ x∈H, w x≠0) →
      (∀ s∈S, ∀ x∈H, eval x (polar F s)=u s*(w x)^2) →
      planeHeight (S ⊓ u.ker)*planeHeight (H ⊓ w.ker)^2 ≤
        C*coeffHeight F*planeHeight S*planeHeight H^2 := by
  classical
  obtain ⟨a,ha,first⟩ := relativeHyperplane_tests K n m
  obtain ⟨b,hb,second⟩ := relativeHyperplane_tests K n l
  obtain ⟨q,hq,balance⟩ := cubicFrame_balanceCoefficients K
  obtain ⟨d,hd,estimate⟩ := cubicPolar_width K n
  let c := d*q*a*b^2
  have hc : 1 ≤ c := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hd hq) ha) (one_le_pow₀ hb)
  refine ⟨c,hc,?_⟩
  intro F S H u w hom rankS rankH nu nw formula
  obtain ⟨s,bs,ns,js⟩ := first S u rankS nu
  obtain ⟨x,bx,nx,jx⟩ := second H w rankH nw
  obtain ⟨t,coeff⟩ := balance n F
  have th : ((t:K) • F).IsHomogeneous 3 := by simpa only [smul_eq_C_mul] using hom.C_mul (t:K)
  have scale (v : Vec K n) : polar ((t:K) • F) v=MvPolynomial.C (t:K)*polar F v := by
    simp only [polar,smul_eq_C_mul,pderiv_C_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ ↦ by ring)
  let V := c*coeffHeight F*planeHeight S*planeHeight H^2
  have oneV : 1 ≤ V := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hc (Height.one_le_mulHeight _)) (Height.one_le_mulHeight _))
    (one_le_pow₀ (Height.one_le_mulHeight _))
  let values (i : (Fin (m+1)→Fin n) × (Fin (l+1)→Fin n)) := u (s i.1)*(w (x i.2))^2
  have raw (i) : integralWidth ((t:K)*values i) V := by
    obtain ⟨j,h⟩ := i
    have sp := (bs j).2
    have xp := (bx h).2
    have e := estimate _ th (mul_nonneg (zero_le_one.trans hq) (Height.mulHeight_pos _).le)
      (mul_nonneg (zero_le_one.trans hb) (Height.mulHeight_pos _).le)
      (mul_nonneg (zero_le_one.trans ha) (Height.mulHeight_pos _).le) coeff _ _ xp sp
    rw [scale,map_mul,eval_C,formula _ (bs j).1 _ (bx h).1] at e
    apply (show d*(q*coeffHeight F)*(b*planeHeight H)^2*(a*planeHeight S)=V by dsimp [V,c]; ring) ▸ e
  have height := height_of_integralWidth (fun i ↦ (t:K)*values i) oneV raw
  change Height.mulHeight ((t:K) • values) ≤ V at height
  rw [Height.mulHeight_smul_eq_mulHeight _ t.ne_zero] at height
  have nonzeroSquare : (w ∘ x)^2 ≠ 0 := by
    intro zero
    apply nx
    funext i
    exact (pow_eq_zero_iff (by decide : 2≠0)).mp (congrFun zero i)
  have j := Height.mulHeight_fun_mul_eq ns nonzeroSquare
  change Height.mulHeight values=Height.mulHeight (u ∘ s)*Height.mulHeight ((w ∘ x)^2) at j
  rwa [j,Height.mulHeight_pow,js,jx] at height

end DimensionGrowth
