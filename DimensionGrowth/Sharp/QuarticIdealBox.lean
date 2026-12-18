/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.IntegralSections.SectionIdealDensity
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum

public import DimensionGrowth.Sharp.QuarticDensity
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.IntegralSections.SectionCongruenceBoxes

/-! Quartic version of SectionCongruenceBoxes.  -/

@[expose] public noncomputable section
open NumberField MvPolynomial Module UniqueFactorizationMonoid
namespace DimensionGrowth
theorem sectionQuartic_threeColumnIdeal (K : Type) [Field K] [NumberField K] (n : ℕ)
    {η : ℝ} (hη : 0 < η) :
    ∃ C ≥ (1:ℝ), ∀ Q : Poly (𝓞 K) (n+1), Q.IsHomogeneous 4 → quarticGridContent Q ≠ ⊥ →
      ∀ I : Ideal (𝓞 K), I ≠ ⊥ → ∀ L : Fin 3 → ℝ, (∀ i, (I.absNorm:ℝ) ≤ L i) →
        CardBound {x : Fin 3 → Vec (𝓞 K) (n+1) | ∀ i, x i ∈ sectionCongruenceColumn Q I (L i)}
          (C*(quarticGridContent Q).absNorm*(∏ i, L i)^(n+1)*(I.absNorm:ℝ)^(η-3/4)) := by
  classical
  obtain ⟨C, hC, loss⟩ := idealPrimeSupport_weight K (by norm_num : 1 ≤ (256:ℝ)) hη
  let c := (3:ℝ)^finrank ℚ K
  let d := n+1
  have hc : 1 ≤ c := one_le_pow₀ (by norm_num)
  refine ⟨C*(c^d)^3, one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (one_le_pow₀ hc)), ?_⟩
  intro Q hom nz I hI L wide
  let q : ℝ := I.absNorm
  let Z : ℝ := (sectionResidueZeros Q I).ncard
  let N : ℝ := (quarticGridContent Q).absNorm
  have hq : 0 < q := by dsimp only [q]; exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI)
  have side (i) : CardBound (sectionCongruenceColumn Q I (L i)) (Z * (c*(L i/q))^d) := by
    have actual := sectionColumn_lifts Q I hI (hq.le.trans (wide i))
    change CardBound _ (Z*(c*max 1 (L i/q))^d) at actual
    rwa [max_eq_right ((one_le_div hq).mpr (wide i))] at actual
  have finiteDensity : Z^4*q ≤ (256:ℝ)^(normalizedFactors I).toFinset.card * N * (q^d)^4 := by
    dsimp only [Z, q, d, N]
    exact_mod_cast sectionQuartic_idealDensity Q hom nz I hI
  have normed : Z^3/(q^d)^3 ≤ C*N*q^(η-3/4) := by
    have nn : 1 ≤ N := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp nz))
    have oq : 1 ≤ q := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hI))
    let M := C*N*q^η
    have mo : 1 ≤ M := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC nn)
      (Real.one_le_rpow oq hη.le)
    have f : Z^4*q ≤ M*(q^d)^4 := calc
      _ ≤ C*q^η*N*(q^d)^4 := finiteDensity.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (loss I hI) (Nat.cast_nonneg _)) (by positivity))
      _ = _ := by dsimp [M]; ring
    rw [Real.rpow_sub hq,←mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by positivity)
    have eq : (q^(3/4:ℝ))^4 = q^3 := by rw [←Real.rpow_mul_natCast hq.le]; norm_num
    change _ ≤ (M*(q^d)^3)^4
    calc
      _ = (Z^4*q)^3 := by rw [mul_pow,eq]; ring
      _ ≤ (M*(q^d)^4)^3 := pow_le_pow_left₀ (by dsimp [Z]; positivity) f _
      _ = M^3*((q^d)^3)^4 := by ring
      _ ≤ _ := by rw [mul_pow M]; gcongr; norm_num





  have volume : 0 ≤ (c^d)^3 * (∏ i, L i)^d := mul_nonneg
    (pow_nonneg (pow_nonneg (zero_le_one.trans hc) _) _) (pow_nonneg (Finset.prod_nonneg (fun i _ ↦ hq.le.trans (wide i))) _)
  apply (CardBound.pi side).weaken
  calc
    _ = ((c^d)^3 * (∏ i, L i)^d) * (Z^3/(q^d)^3) := by
      simp only [Fin.prod_univ_three, mul_pow, div_pow]; ring
    _ ≤ ((c^d)^3 * (∏ i, L i)^d) * (C*N*q^(η-3/4)) := mul_le_mul_of_nonneg_left normed volume
    _ = _ := by change _ = C*(c^d)^3*N*(∏ i, L i)^d*q^(η-3/4); ring

end DimensionGrowth
