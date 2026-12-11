/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.PlaneIntersection
import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.ProjectiveCoverFromResidues
import DimensionGrowth.Proofs.Algebra.FiniteFields.FiniteFieldOddCubic

/-! Auxiliary covers in the height and projection reductions and the projective conic bound used
in the cubic surface count and the conic height estimates. -/

public noncomputable section
namespace DimensionGrowth

/-- Absorb the logarithm of the coefficient height without changing its
negative exponent. The estimate is uniform even when h is arbitrarily large. -/
theorem coverLogAbsorption {a b η : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hη : 0 < η) :
    ∃ L : ℝ, 0 < L ∧ ∀ T h : ℝ, 2 ≤ T → 0 < h →
      1 + Real.log (2*T) + T^a*h^(-b)*(1+Real.log (2*h)) ≤
      L*T^η * (1+T^a*h^(-b)) := by
  let C₀ := 1 + Real.log 2 + 1/b + 1/η
  let C₁ := 1 + Real.log 2 + (a/b)/η
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hC₀ : 0 < C₀ := by dsimp only [C₀]; positivity
  refine ⟨max C₀ C₁, lt_max_of_lt_left hC₀, ?_⟩
  intro T h hT hh
  have hp : 0 < T := by linarith
  have hpow := Real.one_le_rpow (by linarith : 1 ≤ T) hη.le
  let y := T^a*h^(-b)
  have hy : 0 < y := mul_pos (Real.rpow_pos_of_pos hp _) (Real.rpow_pos_of_pos hh _)
  have hlog : Real.log y = a*Real.log T - b*Real.log h := by
    simp only [y, Real.log_mul (Real.rpow_pos_of_pos hp _).ne' (Real.rpow_pos_of_pos hh _).ne',
      Real.log_rpow hp, Real.log_rpow hh]; ring
  have hs := mul_le_mul_of_nonneg_left (Real.log_le_self (inv_nonneg.mpr hy.le)) hy.le
  rw [Real.log_inv, mul_inv_cancel₀ hy.ne'] at hs
  have hmix : y * Real.log h ≤ (a/b) * Real.log T * y + 1/b := by
    apply (mul_le_mul_iff_of_pos_right hb).mp
    rw [hlog] at hs
    calc
      y * Real.log h * b ≤ a*Real.log T*y + 1 := by linarith only [hs]
      _ = ((a/b)*Real.log T*y+1/b)*b := by field_simp
  have bound (A D : ℝ) (hA : 0 ≤ A) (hD : 0 ≤ D) :
      A + D*Real.log T ≤ (A + D/η)*T^η := by
    calc
      _ ≤ A*T^η + D*(T^η/η) := add_le_add (le_mul_of_one_le_right hA hpow)
        (mul_le_mul_of_nonneg_left (Real.log_le_rpow_div hp.le hη) hD)
      _ = _ := by ring
  have h₀ := bound (1+Real.log 2+1/b) 1 (by positivity) zero_le_one
  have h₁ := bound (1+Real.log 2) (a/b) (by positivity) (div_nonneg ha hb.le)
  rw [Real.log_mul (by norm_num) hp.ne', Real.log_mul (by norm_num) hh.ne']
  change 1+(Real.log 2+Real.log T)+y*(1+(Real.log 2+Real.log h)) ≤ _
  calc
    _ ≤ C₀*T^η + y*(C₁*T^η) := by
      dsimp only [C₀, C₁]
      linarith only [hmix, h₀, mul_le_mul_of_nonneg_left h₁ hy.le]
    _ ≤ (max C₀ C₁)*T^η + y*((max C₀ C₁)*T^η) :=
      add_le_add (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)) hy.le)
    _ = _ := by ring

private theorem covering_weaken {K : Type} [Field K] [NumberField K] {n : ℕ} {F : Poly K n}
    {T u v : ℝ} (h : covering F T u) (hu : u ≤ v) : covering F T v := by
  obtain ⟨m,G, hm, facts⟩ := h
  exact ⟨m,G, hm.trans hu, facts⟩

private theorem fixedDegreeCoverAt (K : Type) [Field K] [NumberField K]
    (e δ : ℕ) (he : 1 ≤ e) (hδ : 2 ≤ δ) (ps : projectiveCoverAt K e δ) (η : ℝ) (hη : 0 < η) :
    let r := (δ:ℝ) ^ (1/(e:ℝ))
    ∃ D : ℝ, 0 < D ∧ ∀ (F : Poly K (e+2)) (T : ℝ), geoForm δ F → 2 ≤ T →
      covering F T (D*T^η*(1+T^(((e:ℝ)+1)/(e*r))*coeffHeight F^(-1/((e:ℝ)*δ*r)))) := by
  intro r
  obtain ⟨A, cover⟩ := ps
  have he' : (0:ℝ) < e := by exact_mod_cast he
  have hδ' : (0:ℝ) < δ := by exact_mod_cast (show 0 < δ by omega)
  have hr : 0 < r := Real.rpow_pos_of_pos hδ' _
  let a := ((e:ℝ)+1)/(e*r)
  let b := 1/((e:ℝ)*δ*r)
  obtain ⟨L, hL, bound⟩ := coverLogAbsorption (a := a) (b := b) (by dsimp only [a]; positivity)
    (by dsimp only [b]; positivity) hη
  refine ⟨max 1 A * L, mul_pos (zero_lt_one.trans_le (le_max_left ..)) hL, ?_⟩
  intro F T hf hT
  let h := coeffHeight F
  have hh : 1 ≤ h := Height.one_le_mulHeight _
  have hp : 0 < h := zero_lt_one.trans_le hh
  have ht : 0 < T := by linarith
  let E := 1+Real.log (2*T)+T^a*h^(-b)*(1+Real.log (2*h))
  have hE : 0 ≤ E := by
    have ht' : 0 ≤ Real.log (2*T) := Real.log_nonneg (by linarith)
    have hh' : 0 ≤ Real.log (2*h) := Real.log_nonneg (by linarith)
    dsimp only [E]; positivity
  apply covering_weaken (cover F T hf hT)
  simp only [projectiveCoverCost,neg_div]
  change A*E ≤ (max 1 A * L)*T^η*(1+T^a*h^(-b))
  calc
    _ ≤ max 1 A * E := mul_le_mul_of_nonneg_right (le_max_right ..) hE
    _ ≤ max 1 A * (L*T^η*(1+T^a*h^(-b))) := mul_le_mul_of_nonneg_left
      (bound T h hT hp) (zero_le_one.trans (le_max_left ..))
    _ = _ := by ring

theorem fixedDegreeCover (ps : Claim.globalProjectiveCover) (K : Type) [Field K] [NumberField K]
    (e δ : ℕ) (he : 1 ≤ e) (hδ : 2 ≤ δ) (η : ℝ) (hη : 0 < η) :
    let r := (δ:ℝ) ^ (1/(e:ℝ))
    ∃ D : ℝ, 0 < D ∧ ∀ (F : Poly K (e+2)) (T : ℝ), geoForm δ F → 2 ≤ T →
      covering F T (D*T^η*(1+T^(((e:ℝ)+1)/(e*r))*coeffHeight F^(-1/((e:ℝ)*δ*r)))) :=
  fixedDegreeCoverAt K e δ he hδ (ps K e δ he hδ) η hη

/-- The coefficient-sensitive plane-conic estimate over any fixed number
field follows from the proved finite-field quadric bound and plane Bézout. -/
theorem projectivePlaneConic_count (K : Type) [Field K] [NumberField K] (η : ℝ) (hη : 0 < η) :
    ∃ C > (0:ℝ), ∀ (F : Poly K 3) (T : ℝ), geoForm 2 F → 2 ≤ T →
      CardBound (atHeight (hypersurface F) T) (C*T^η*(1+T*coeffHeight F^(-1/4:ℝ))) := by
  obtain ⟨V,hV,conic⟩ := fixedDegreeCoverAt K 1 2 (by decide) (by decide)
    (projectiveQuadricCover K 1 (by decide)) η hη
  refine ⟨2*V,by positivity,?_⟩
  intro F T hf hT
  obtain ⟨m,G,hm,hg,hnd,contain⟩ := conic F T hf hT
  norm_num at hm
  let S := atHeight (hypersurface F) T
  have hfin : S.Finite := atHeight_finite _ _
  have hcard := projectivePlaneIntersection_card hf.1 hf.irreducible hg hnd hfin.toFinset
    (fun x hx ↦ (hfin.mem_toFinset.mp hx).1) (fun x hx ↦ contain (hfin.mem_toFinset.mp hx))
  rw [← Set.ncard_eq_toFinset_card S hfin] at hcard
  refine ⟨hfin,(show (S.ncard:ℝ) ≤ 2*(m:ℝ) by exact_mod_cast hcard).trans ?_⟩
  calc _ ≤ 2*(V*T^η*(1+T*coeffHeight F^(-1/4:ℝ))) :=
                mul_le_mul_of_nonneg_left (by simpa only [neg_div] using hm) (by norm_num)
       _ = _ := by ring

/-- The cubic surface cover and the conic point bound over any fixed
number field, using the determinant only in its good residue characteristics. -/
theorem surfaceAndConicCovers : Claim.surfaceAndConicCovers := by
  intro K _ _ η hη
  obtain ⟨U, _, surf⟩ := fixedDegreeCoverAt K 2 3 (by decide) (by decide)
    (projectiveCubicCover K 2 (by decide)) η hη
  obtain ⟨V, _, conic⟩ := projectivePlaneConic_count K η hη
  refine ⟨max U V, fun T hT ↦ ⟨?_, ?_⟩⟩
  · intro F hf
    have hu := surf F T hf hT
    have hd : ((2:ℝ)+1)/(2*Real.sqrt 3) = Real.sqrt 3/2 := by
      field_simp
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    change covering F T (U*T^η*(1+T^(((2:ℝ)+1)/(2*(3:ℝ)^(1/2:ℝ)))*
      coeffHeight F^(-1/(2*3*(3:ℝ)^(1/2:ℝ))))) at hu
    rw [← Real.sqrt_eq_rpow, hd, show (2:ℝ)*3 = 6 by norm_num] at hu
    have hh : 0 < coeffHeight F := Height.mulHeight_pos _
    exact covering_weaken hu (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)) (by positivity))
  · intro F hf
    have hh : 0 < coeffHeight F := Height.mulHeight_pos _
    exact (conic F T hf hT).weaken (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)) (by positivity))

theorem surfaceAndConicCovers_of_published : Inference.surfaceAndConicCovers :=
  fun _ ↦ surfaceAndConicCovers

end DimensionGrowth
