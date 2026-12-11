/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectedBoundaryHeight
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.VaryingPlanePointCount

/-! The quartic row of the ordinary residue-class count in the strong coefficient-height cutoff.
Either the affine degree drops at the selected prime or its norm is
paid for by the full projected boundary in a chart of degree four. -/

public noncomputable section
open Filter NumberField
namespace DimensionGrowth

/-- In the no-drop case the weakest sufficient lower bound on the
relative height of a rational boundary root is P^(1/4) / A. If there
are no rational roots, the nonlinear discriminants alone suffice. -/
theorem ordinaryQuartic_weightedHeight (K : Type) [Field K] [NumberField K] (A : ℝ) (hA : 1 ≤ A) :
    ∃ D ≥ (1:ℝ), ∀ (g : Poly (Integers K) 2) (T : ℝ), g.totalDegree = 4 →
      ∀ (k : Type) [Field k] (red : Integers K →+* k), Function.Surjective red →
      let P := RingHom.ker red
      let p := planeBoundaryPolynomial g
      (MvPolynomial.map red g ≠ 0 ∧ (MvPolynomial.map red g).totalDegree < 4 ∨
        p.natDegree = 4 ∧ projectedBoundaryChart p P ∧
        ∀ x : K, p.IsRoot x → (P.absNorm:ℝ)^(1/4:ℝ) ≤ A*Height.mulHeight₁ x) →
      (P.absNorm:ℝ) ≤ D*weightedCoefficientHeight g T := by
  obtain ⟨D,hD,height⟩ := projectedBoundary_weightedHeight K A hA
  refine ⟨D,hD,?_⟩
  intro g T deg k _ red sur P p alt
  rcases alt with ⟨nr,drop⟩ | ⟨dp,chart,linear⟩
  · have gain := degreeDrop_le_weightedHeight g red sur nr (drop.trans_eq deg.symm) T
    exact gain.trans (le_mul_of_one_le_left ((Nat.cast_nonneg _).trans gain) hD)
  · let : P.IsMaximal := RingHom.ker_isMaximal_of_surjective red sur
    have nP : P ≠ ⊥ := NeZero.ne P
    have gain := height g T (by omega) deg.le (dp.trans deg.symm) P nP chart (1/4) linear
    have exponent : ((g.totalDegree:ℝ)-p.roots.card)/4+1/4*(p.roots.card:ℝ) = 1 := by rw [deg]; push_cast; ring
    change (P.absNorm:ℝ)^(((g.totalDegree:ℝ)-p.roots.card)/4+1/4*(p.roots.card:ℝ)) ≤ _ at gain
    rwa [exponent,Real.rpow_one] at gain

/-- The varying quartic in the original plane box costs
O(B^η max(1,T^(1/4) P^(-1/16))). The constant is chosen before the
equation and the prime. The finite-place estimates enter through
the other-prime determinant theorem in the unprescribed plane count. -/
theorem ordinaryQuartic_pointCount (bounds : Claim.otherPrimesGain)
    (K : Type) [Field K] [NumberField K] (A η : ℝ) (hA : 1 ≤ A) (hη : 0 < η) :
    ∃ C ≥ (1:ℝ), ∀ᶠ B : ℝ in atTop, ∀ (g : Poly (Integers K) 2) (T : ℝ),
      1 ≤ T → T ≤ B^A → g.totalDegree = 4 →
      let f := MvPolynomial.map (algebraMap (Integers K) K) g
      Irreducible (geometric f) → ∀ (k : Type) [Field k] (red : Integers K →+* k), Function.Surjective red →
      let P := RingHom.ker red
      let p := planeBoundaryPolynomial g
      (MvPolynomial.map red g ≠ 0 ∧ (MvPolynomial.map red g).totalDegree < 4 ∨
        p.natDegree = 4 ∧ projectedBoundaryChart p P ∧
        ∀ x : K, p.IsRoot x → (P.absNorm:ℝ)^(1/4:ℝ) ≤ A*Height.mulHeight₁ x) →
      CardBound (zeroBox f T) (C*B^η*max 1 (T^(1/4:ℝ)*(P.absNorm:ℝ)^(-1/16:ℝ))) := by
  obtain ⟨D,hD,height⟩ := ordinaryQuartic_weightedHeight K A hA
  have posD := zero_lt_one.trans_le hD
  refine ⟨32*D,by linarith,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),varyingPlaneCurve_unprescribed bounds K (e := 4) (by decide)
    (by decide) A η hA hη] with B hB count
  intro g T one cap deg f irr k _ red sur P p alt
  let : P.IsMaximal := RingHom.ker_isMaximal_of_surjective red sur
  have posP : 0 < (P.absNorm:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp (NeZero.ne P)))
  let M := weightedCoefficientHeight g T
  have gain := height g T deg k red sur alt
  have lower : (P.absNorm:ℝ)/D ≤ M := (div_le_iff₀ posD).mpr (by simpa only [mul_comm D] using gain)
  have negative := Real.rpow_le_rpow_of_nonpos (div_pos posP posD) lower (by norm_num : (-1/16:ℝ) ≤ 0)
  have scaling : M^(-1/16:ℝ) ≤ D*(P.absNorm:ℝ)^(-1/16:ℝ) := calc
    _ ≤ ((P.absNorm:ℝ)/D)^(-1/16:ℝ) := negative
    _ = D^(1/16:ℝ)*(P.absNorm:ℝ)^(-1/16:ℝ) := by
      rw [Real.div_rpow posP.le posD.le,div_eq_mul_inv,← Real.rpow_neg posD.le,mul_comm]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_right (by
      simpa using (Real.rpow_le_rpow_of_exponent_le hD (by norm_num : (1/16:ℝ) ≤ 1))) (Real.rpow_nonneg posP.le _)
  have original := count g T one cap deg irr
  norm_num only [Nat.cast_ofNat, show (4:ℝ)^2 = 16 by norm_num] at original
  rw [show -(1/16:ℝ) = -1/16 by ring] at original
  apply original.weaken
  have mx : max 1 (T^(1/4:ℝ)*M^(-1/16:ℝ)) ≤ D*max 1 (T^(1/4:ℝ)*(P.absNorm:ℝ)^(-1/16:ℝ)) := by
    apply max_le
    · exact one_le_mul_of_one_le_of_one_le hD (le_max_left ..)
    · calc
        _ ≤ T^(1/4:ℝ)*(D*(P.absNorm:ℝ)^(-1/16:ℝ)) :=
          mul_le_mul_of_nonneg_left scaling (Real.rpow_nonneg (zero_le_one.trans one) _)
        _ = D*(T^(1/4:ℝ)*(P.absNorm:ℝ)^(-1/16:ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right ..) posD.le
  calc
    _ ≤ 32*B^η*(D*max 1 (T^(1/4:ℝ)*(P.absNorm:ℝ)^(-1/16:ℝ))) :=
      mul_le_mul_of_nonneg_left mx (by positivity)
    _ = _ := by ring

/-- Insert the scales of the strong coefficient-height cutoff, allowing a fixed dilation on both scales.
The exponent 31/352 concerns the points of one ordinary quartic. -/
theorem ordinaryQuartic_scales {B T P L ζ : ℝ} (one : 1 ≤ B) (scale : 1 ≤ L) (loss : 0 ≤ ζ)
    (width : 0 ≤ T) (cap : T ≤ L*B^(5/11+ζ)) (norm : B^(9/22:ℝ) ≤ L*P) :
    max 1 (T^(1/4:ℝ)*P^(-1/16:ℝ)) ≤ L * B^(31/352+ζ/4) := by
  have bp := zero_lt_one.trans_le one
  have lp := zero_lt_one.trans_le scale
  have lower : B^(9/22:ℝ)/L ≤ P := (div_le_iff₀ lp).mpr (by rwa [mul_comm])
  have t := Real.rpow_le_rpow width cap (by norm_num : (0:ℝ) ≤ 1/4)
  have p := Real.rpow_le_rpow_of_nonpos (div_pos (Real.rpow_pos_of_pos bp _) lp) lower (by norm_num : (-1/16:ℝ) ≤ 0)
  apply max_le
  · exact one_le_mul_of_one_le_of_one_le scale (Real.one_le_rpow one (by linarith))
  calc
    _ ≤ (L*B^(5/11+ζ))^(1/4:ℝ) * (B^(9/22:ℝ)/L)^(-1/16:ℝ) :=
      mul_le_mul t p (Real.rpow_nonneg ((div_pos (Real.rpow_pos_of_pos bp _) lp).le.trans lower) _) (by positivity)
    _ = L^(5/16:ℝ)*B^(31/352+ζ/4) := by
      rw [Real.mul_rpow lp.le (Real.rpow_nonneg bp.le _),
        Real.div_rpow (Real.rpow_nonneg bp.le _) lp.le,div_eq_mul_inv _ (L^(-1/16:ℝ)),← Real.rpow_neg lp.le,
        ← Real.rpow_mul bp.le,← Real.rpow_mul bp.le]
      rw [show L^(1/4:ℝ)*B^((5/11+ζ)*(1/4))*(B^((9/22:ℝ)*(-1/16))*L^(-(-1/16:ℝ))) =
        (L^(1/4:ℝ)*L^(-(-1/16:ℝ)))*(B^((5/11+ζ)*(1/4))*B^((9/22:ℝ)*(-1/16))) by ring,
        ← Real.rpow_add lp,← Real.rpow_add bp]
      congr 2 <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by
      simpa using (Real.rpow_le_rpow_of_exponent_le scale (by norm_num : (5/16:ℝ) ≤ 1))) (Real.rpow_nonneg bp.le _)

end DimensionGrowth
