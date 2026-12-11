/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.IntegralSections.SectionIdealDensity
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum

/-! Lifts of the three congruence columns to the original integral boxes of the short-section
counts for cubic fivefolds and sixfolds. Each column has its own width and all three use the same
ideal. -/

@[expose] public noncomputable section
open NumberField MvPolynomial Module UniqueFactorizationMonoid
namespace DimensionGrowth

theorem CardBound.pi {ι : Type*} [Fintype ι] {V : ι → Type*} {S : ∀ i, Set (V i)}
    {B : ι → ℝ} (bounds : ∀ i, CardBound (S i) (B i)) :
    CardBound {x : ∀ i, V i | ∀ i, x i ∈ S i} (∏ i, B i) := by
  classical
  let side i := (bounds i).1.toFinset
  have eq : {x : ∀ i, V i | ∀ i, x i ∈ S i} = (Fintype.piFinset side : Set (∀ i, V i)) := by
    ext x
    simp [side]
  rw [eq]
  refine ⟨Finset.finite_toSet _, ?_⟩
  rw [Set.ncard_coe_finset, Fintype.card_piFinset, Nat.cast_prod]
  exact Finset.prod_le_prod₀ (fun i _ ↦ Nat.cast_nonneg (side i).card)
    (fun i _ ↦ by simpa only [side, ← Set.ncard_eq_toFinset_card] using (bounds i).2)

def sectionCongruenceColumn {K : Type} [Field K] [NumberField K] {m : ℕ}
    (Q : Poly (𝓞 K) m) (I : Ideal (𝓞 K)) (L : ℝ) : Set (Vec (𝓞 K) m) :=
  {x | (∀ i, integralWidth (x i:K) L) ∧ eval x Q ∈ I}

/-- Each vector residue class has at most the product of its coordinate
packing bounds in the original box. -/
theorem sectionColumn_lifts {K : Type} [Field K] [NumberField K] {m : ℕ}
    (Q : Poly (𝓞 K) m) (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) {L : ℝ} (hL : 0 ≤ L) :
    CardBound (sectionCongruenceColumn Q I L)
      ((sectionResidueZeros Q I).ncard * (3^finrank ℚ K * max 1 (L/I.absNorm))^m) := by
  classical
  let := Ring.HasFiniteQuotients.finiteQuotient hI
  let r := Ideal.Quotient.mk I
  let lift (z : 𝓞 K ⧸ I) := (Ideal.Quotient.mk_surjective z).choose
  have repr (z : 𝓞 K ⧸ I) : r (lift z) = z := (Ideal.Quotient.mk_surjective z).choose_spec
  let side (z : 𝓞 K ⧸ I) := {t : 𝓞 K | t-lift z ∈ I ∧ integralWidth (t:K) L}
  let fibre (y : sectionResidueZeros Q I) := {x : Vec (𝓞 K) m | ∀ i, x i ∈ side (y.val i)}
  have bounds (y : sectionResidueZeros Q I) :
      CardBound (fibre y) (((3:ℝ)^finrank ℚ K * max 1 (L/I.absNorm))^m) := by
    simpa only [Fin.prod_const] using CardBound.pi (fun i ↦ idealCosetWidth_card I hI (lift (y.val i)) L hL)
  apply cardBound_of_set_cover ⟨Set.toFinite _, le_rfl⟩ _ fibre _ (by positivity) bounds
  intro x hx
  have zero : r ∘ x ∈ sectionResidueZeros Q I :=
    (MvPolynomial.map_eval r x Q).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hx.2)
  refine ⟨⟨r ∘ x, zero⟩, fun i ↦ ⟨Ideal.Quotient.eq.mp (repr (r (x i))).symm, hx.1 i⟩⟩

/-- For NI no larger than any of the three widths, all three original
columns together cost O((N gridContent) (NI)^(η-1)) of the box volume.
The modulus may be the unit ideal or a product of ramified prime powers. -/
theorem sectionCubic_threeColumnIdeal (K : Type) [Field K] [NumberField K] (n : ℕ)
    {η : ℝ} (hη : 0 < η) :
    ∃ C ≥ (1:ℝ), ∀ Q : Poly (𝓞 K) (n+1), Q.IsHomogeneous 3 → sectionGridContent Q ≠ ⊥ →
      ∀ I : Ideal (𝓞 K), I ≠ ⊥ → ∀ L : Fin 3 → ℝ, (∀ i, (I.absNorm:ℝ) ≤ L i) →
        CardBound {x : Fin 3 → Vec (𝓞 K) (n+1) | ∀ i, x i ∈ sectionCongruenceColumn Q I (L i)}
          (C*(sectionGridContent Q).absNorm*(∏ i, L i)^(n+1)*(I.absNorm:ℝ)^(η-1)) := by
  classical
  obtain ⟨C, hC, loss⟩ := idealPrimeSupport_weight K (by norm_num : 1 ≤ (27:ℝ)) hη
  let c := (3:ℝ)^finrank ℚ K
  let d := n+1
  have hc : 1 ≤ c := one_le_pow₀ (by norm_num)
  refine ⟨C*(c^d)^3, one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (one_le_pow₀ hc)), ?_⟩
  intro Q hom nz I hI L wide
  let q : ℝ := I.absNorm
  let Z : ℝ := (sectionResidueZeros Q I).ncard
  let N : ℝ := (sectionGridContent Q).absNorm
  have hq : 0 < q := by dsimp only [q]; exact_mod_cast Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI)
  have side (i) : CardBound (sectionCongruenceColumn Q I (L i)) (Z * (c*(L i/q))^d) := by
    have actual := sectionColumn_lifts Q I hI (hq.le.trans (wide i))
    change CardBound _ (Z*(c*max 1 (L i/q))^d) at actual
    rwa [max_eq_right ((one_le_div hq).mpr (wide i))] at actual
  have finiteDensity : Z^3*q ≤ (27:ℝ)^(normalizedFactors I).toFinset.card * N * (q^d)^3 := by
    dsimp only [Z, q, d, N]
    exact_mod_cast sectionCubic_idealDensity Q hom nz I hI
  have normed : Z^3/(q^d)^3 ≤ C*N*q^(η-1) := by
    apply (div_le_iff₀ (pow_pos (pow_pos hq _) _)).mpr
    rw [Real.rpow_sub hq, Real.rpow_one, show C*N*(q^η/q)*(q^d)^3 = (C*q^η*N*(q^d)^3)/q by ring]
    apply (le_div_iff₀ hq).mpr
    exact finiteDensity.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (loss I hI) (Nat.cast_nonneg _)) (by positivity))
  have volume : 0 ≤ (c^d)^3 * (∏ i, L i)^d := mul_nonneg
    (pow_nonneg (pow_nonneg (zero_le_one.trans hc) _) _) (pow_nonneg (Finset.prod_nonneg (fun i _ ↦ hq.le.trans (wide i))) _)
  apply (CardBound.pi side).weaken
  calc
    _ = ((c^d)^3 * (∏ i, L i)^d) * (Z^3/(q^d)^3) := by
      simp only [Fin.prod_univ_three, mul_pow, div_pow]; ring
    _ ≤ ((c^d)^3 * (∏ i, L i)^d) * (C*N*q^(η-1)) := mul_le_mul_of_nonneg_left normed volume
    _ = _ := by change _ = C*(c^d)^3*N*(∏ i, L i)^d*q^(η-1); ring

end DimensionGrowth
