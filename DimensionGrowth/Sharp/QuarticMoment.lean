/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SectionMatrixMoment
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.MinimumFrameCoordinates

public import DimensionGrowth.Sharp.QuarticMatrix

/-! Quartic version of NegativeSectionMoment.  -/

@[expose] public noncomputable section
open NumberField Module MvPolynomial
namespace DimensionGrowth

/-- All rank-four subspaces in the window. The restriction may even vanish. -/
def sectionWindow (K : Type) [Field K] [NumberField K] (n : ℕ) (D J : ℝ) :=
  {U : Submodule K (Vec K n) | finrank K U = 4 ∧ D ≤ planeHeight U ∧ planeHeight U ≤ 2*D ∧
    J ≤ relMinimum U 1 ∧ relMinimum U 1 ≤ 2*J}

private theorem sectionWidth_budget (n : ℕ) {A a M c B D H J t P S α θ : ℝ}
    (hA : 1 ≤ A) (ha : 1 ≤ a) (hM : 1 ≤ M) (hc : 1 ≤ c) (hB : 1 ≤ B) (hD : 1 ≤ D)
    (hH : 1 ≤ H) (hJ : 1 ≤ J) (hα : 0 ≤ α) (hθ : 0 ≤ θ)
    (coeff : H ≤ B^A) (cutoff : D ≤ A*B) (volume : P ≤ M*D) (width : t ≤ P)
    (lo : J ≤ t) (hi : t ≤ 8*J)
    (raw : S*(P/t^4) ≤ c*(H*(a*t)^4)^θ*(a^4*P)^(n+1)*
      ((H*(a*t)^4)^(-α)+(a*t)^(-9/16:ℝ)+(a*t)⁻¹)) :
    S ≤ (c*((a*M*A)^4)^θ*(a^4)^(n+1)*M^n*8^4)*B^((A+4)*θ)*D^n*J^4*
      ((H*J^4)^(-α)+J^(-9/16:ℝ)+J⁻¹) := by
  have pb := zero_lt_one.trans_le hB
  have pj := zero_lt_one.trans_le hJ
  have pt := pj.trans_le lo
  have pp := pt.trans_le width
  have ph := zero_lt_one.trans_le hH
  have pa := zero_lt_one.trans_le ha
  have pm := zero_lt_one.trans_le hM
  have pc := zero_lt_one.trans_le hc
  let w := a*t
  let T := H*w^4
  let G (j : ℝ) := (H*j^4)^(-α)+j^(-9/16:ℝ)+j⁻¹
  have wide : J ≤ w := lo.trans (le_mul_of_one_le_left pt.le ha)
  have cap : w ≤ (a*M*A)*B := calc
    _ ≤ a*(M*D) := mul_le_mul_of_nonneg_left (width.trans volume) pa.le
    _ ≤ a*(M*(A*B)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left cutoff pm.le) pa.le
    _ = _ := by ring
  have tmp : T ≤ (a*M*A)^4 * B^(A+4) := calc
    _ ≤ B^A*((a*M*A)*B)^4 := mul_le_mul coeff (pow_le_pow_left₀ (pj.trans_le wide).le cap 4)
      (pow_nonneg (pj.trans_le wide).le _) (Real.rpow_nonneg pb.le _)
    _ = _ := by rw [Real.rpow_add pb, mul_pow]; norm_num; ring
  have wloss : T^θ ≤ ((a*M*A)^4)^θ * B^((A+4)*θ) := by
    have upper := Real.rpow_le_rpow (mul_nonneg ph.le (pow_nonneg (pj.trans_le wide).le _)) tmp hθ
    rwa [Real.mul_rpow (by positivity : 0 ≤ (a*M*A)^4) (Real.rpow_nonneg pb.le _), ← Real.rpow_mul pb.le] at upper
  have gain : G w ≤ G J := by
    refine add_le_add (add_le_add ?_ ?_) (inv_anti₀ pj wide)
    · exact Real.rpow_le_rpow_of_nonpos (mul_pos ph (pow_pos pj _))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pj.le wide 4) ph.le) (neg_nonpos.mpr hα)
    · exact Real.rpow_le_rpow_of_nonpos pj wide (by norm_num)
  have pg (j) (pos : 0 ≤ j) : 0 ≤ G j := add_nonneg
    (add_nonneg (Real.rpow_nonneg (mul_nonneg ph.le (pow_nonneg pos _)) _) (Real.rpow_nonneg pos _)) (inv_nonneg.mpr pos)
  calc
    S ≤ (c*T^θ*(a^4*P)^(n+1)*G w)/(P/t^4) := (le_div_iff₀ (div_pos pp (pow_pos pt 4))).mpr raw
    _ = c*T^θ*(a^4)^(n+1)*P^n*t^4*G w := by rw [mul_pow, pow_succ P n]; field_simp
    _ ≤ c*(((a*M*A)^4)^θ * B^((A+4)*θ))*(a^4)^(n+1)*(M*D)^n*(8*J)^4*G J := by
      apply mul_le_mul _ gain (pg w (pj.trans_le wide).le) (by positivity)
      gcongr
    _ = _ := by dsimp only [G]; rw [mul_pow M, mul_pow 8]; ring

/-- The weighted count for any height dominating the shears of one chosen
minimum frame per subspace, under the coarser cutoff D ≤ A B. -/
theorem sectionQuartic_boundedShearMoment (K : Type) [Field K] [NumberField K] (n : ℕ)
    {A α η : ℝ} (hA : 1 ≤ A) (hα : 0 < α) (small : α < 1/4) (hη : 0 < η) :
    ∃ C A' : ℝ, 2 ≤ A' ∧ ∀ (F : Poly K (n+1)) (B D J : ℝ),
      F.IsHomogeneous 4 → F ≠ 0 → 1 ≤ B → coeffHeight F ≤ B^A → 1 ≤ J → 1 ≤ D → D ≤ A*B →
      ∀ h, dominatesSectionShears F A' h →
      (sectionWindow K (n+1) D J).Finite ∧ (∑ᶠ U ∈ sectionWindow K (n+1) D J, (h U)^(-α)) ≤
        C*B^η*D^n*J^4*((coeffHeight F*J^4)^(-α)+J^(-9/16:ℝ)+J⁻¹) := by
  classical
  let θ := η/(A+5)
  have hθ : 0 < θ := div_pos hη (by linarith)
  obtain ⟨a, ha, transfer⟩ := sectionShear_negativeMoment_transfer K
  obtain ⟨c, hc, matrix⟩ := sectionQuartic_frameBoxMoment K n hα small hθ
  obtain ⟨b, hb, cover⟩ := shortSubspace_minimumWidthCover K (n+1) 4 (by decide) θ hθ
  obtain ⟨_, _, ambient⟩ := ambientSubspaces_height_count K (n+1) 4 (by decide) 1 zero_lt_one
  let M := 2*b
  let E := c*((a*M*A)^4)^θ*(a^4)^(n+1)*M^n*8^4
  let Uc := b*(2*A)^θ
  have hM : 1 ≤ M := by dsimp only [M]; linarith
  have epos : 0 ≤ E := by dsimp only [E]; positivity
  have upos : 0 ≤ Uc := by dsimp only [Uc]; positivity
  refine ⟨Uc*E, 4*a, by linarith, ?_⟩
  intro F B D J hom nf hB coeff hJ hD cutoff h dominates
  have pb := zero_lt_one.trans_le hB
  have pj := zero_lt_one.trans_le hJ
  have pd := zero_lt_one.trans_le hD
  have twoD : 1 ≤ 2*D := by linarith
  have finite : (sectionWindow K (n+1) D J).Finite := (ambient (2*D) twoD).1.subset (fun U h ↦ ⟨h.1,h.2.2.1⟩)
  obtain ⟨m, L, count, widths, bins⟩ := cover (2*D) twoD
  let S := finite.toFinset
  let idx (U : S) := (bins U.val (finite.mem_toFinset.mp U.property).1 (finite.mem_toFinset.mp U.property).2.2.1).choose
  have fits (U : S) := (bins U.val (finite.mem_toFinset.mp U.property).1 (finite.mem_toFinset.mp U.property).2.2.1).choose_spec
  let part (j : Fin m) := Finset.univ.filter (fun U : S ↦ idx U = j)
  let layer (j : Fin m) := (part j).map (Function.Embedding.subtype (fun U ↦ U ∈ S))
  let weight (U : Submodule K (Vec K (n+1))) := (h U)^(-α)
  let G := (coeffHeight F*J^4)^(-α)+J^(-9/16:ℝ)+J⁻¹
  let binBound := E*B^((A+4)*θ)*D^n*J^4*G
  have hH : 1 ≤ coeffHeight F := Height.one_le_mulHeight _
  have pg : 0 ≤ G := add_nonneg (add_nonneg (Real.rpow_nonneg (by positivity) _)
    (Real.rpow_nonneg pj.le _)) (inv_nonneg.mpr pj.le)
  have per (j : Fin m) : ∑ U ∈ layer j, weight U ≤ binBound := by
    have member (U) (hU : U ∈ layer j) :
        U ∈ sectionWindow K (n+1) D J ∧ ∀ i, L j i ≤ 4*relMinimum U (i.val+1) ∧ 2*relMinimum U (i.val+1) ≤ L j i := by
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hU
      have hit := (Finset.mem_filter.mp hv).2
      exact ⟨finite.mem_toFinset.mp v.property, hit ▸ fits v⟩
    rcases (layer j).eq_empty_or_nonempty with empty | ⟨u,hu⟩
    · rw [empty, Finset.sum_empty]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg epos (Real.rpow_nonneg pb.le _)) (pow_nonneg pd.le _))
        (pow_nonneg pj.le _)) pg
    obtain ⟨hL, order, product⟩ := widths j
    let t := L j 0
    let P := ∏ i, L j i
    have wide : t ≤ P := by
      dsimp only [P,t]
      rw [← Finset.mul_prod_erase Finset.univ (L j) (Finset.mem_univ 0)]
      exact le_mul_of_one_le_right (zero_le_one.trans (hL 0)) (Finset.one_le_prod₀ (fun i _ ↦ hL i))
    obtain ⟨mem, interval⟩ := member u hu
    have endpoints := interval 0
    change t ≤ 4*relMinimum u 1 ∧ 2*relMinimum u 1 ≤ t at endpoints
    have lower := mem.2.2.2.1
    have upper := mem.2.2.2.2
    have wt := transfer (n+1) F (L j) (layer j) α hα.le (hL 0) order (fun U hU ↦
      ⟨(member U hU).1.1, (member U hU).2⟩) h dominates
    have bound := matrix F hom nf (fun i ↦ a*L j i) (one_le_mul_of_one_le_of_one_le ha (hL 0))
      (fun i ↦ mul_le_mul_of_nonneg_left (order i) (zero_le_one.trans ha))
    have normProd : (∏ i, a*L j i) = a^4*P := by rw [Finset.prod_mul_distrib, Fin.prod_const]
    rw [normProd] at bound
    exact sectionWidth_budget n hA ha hM hc hB hD hH hJ hα.le hθ.le coeff cutoff
      (product.trans_eq (by dsimp only [M]; ring)) wide (by linarith) (by linarith) (wt.trans bound)
  have num : (m:ℝ) ≤ Uc*B^θ := calc
    _ ≤ b*(2*D)^θ := count
    _ ≤ b*((2*A)*B)^θ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      ((mul_le_mul_of_nonneg_left cutoff (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)) hθ.le) (zero_le_one.trans hb)
    _ = _ := by rw [Real.mul_rpow (by positivity : 0 ≤ 2*A) pb.le]; dsimp only [Uc]; ring
  have loss : B^θ*B^((A+4)*θ) = B^η := by
    rw [← Real.rpow_add pb]
    congr 1
    dsimp only [θ]; field_simp [show A+5 ≠ 0 by linarith]; ring
  refine ⟨finite, ?_⟩
  rw [finsum_mem_eq_finite_toFinset_sum _ finite]
  calc
    _ = ∑ j, ∑ U ∈ layer j, weight U := by
      simp only [layer, Finset.sum_map]
      rw [← S.sum_coe_sort weight]
      exact (Finset.sum_fiberwise_of_maps_to (fun (u : S) _ ↦ Finset.mem_univ (idx u)) (fun u ↦ weight u.val)).symm
    _ ≤ ∑ _j : Fin m, binBound := Finset.sum_le_sum (fun j _ ↦ per j)
    _ = (m:ℝ)*binBound := by simp
    _ ≤ (Uc*B^θ)*binBound := mul_le_mul_of_nonneg_right num (mul_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg epos (Real.rpow_nonneg pb.le _)) (pow_nonneg pd.le _)) (pow_nonneg pj.le _)) pg)
    _ = _ := by
      change (Uc*B^θ)*(E*B^((A+4)*θ)*D^n*J^4*G) = Uc*E*B^η*D^n*J^4*G
      rw [← loss]; ring

/-- The maximum over the bounded integral shears of the starting frame
specified for each subspace. -/
theorem sectionQuartic_shearOrbitMoment (K : Type) [Field K] [NumberField K] (n : ℕ)
    {A α η : ℝ} (hA : 1 ≤ A) (hα : 0 < α) (small : α < 1/4) (hη : 0 < η) :
    ∃ C A' : ℝ, 2 ≤ A' ∧ ∀ (F : Poly K (n+1)) (B D J : ℝ),
      F.IsHomogeneous 4 → F ≠ 0 → 1 ≤ B → coeffHeight F ≤ B^A → 1 ≤ J → 1 ≤ D → D ≤ A*B →
      ∀ seed : Submodule K (Vec K (n+1)) → Fin 4 → Vec K (n+1),
        (∀ U : Submodule K (Vec K (n+1)), finrank K U = 4 → sectionMinFrame U (seed U) 2) →
        (sectionWindow K (n+1) D J).Finite ∧ (∑ᶠ U ∈ sectionWindow K (n+1) D J, (sSup (sectionShearHeights F U (seed U) A'))^(-α)) ≤
          C*B^η*D^n*J^4*((coeffHeight F*J^4)^(-α)+J^(-9/16:ℝ)+J⁻¹) := by
  obtain ⟨C,a,ha,count⟩ := sectionQuartic_boundedShearMoment K n hA hα small hη
  exact ⟨C,a,ha,fun F B D J hom nf hB coeff hJ hD cutoff seed start ↦
    count F B D J hom nf hB coeff hJ hD cutoff _ (sectionShearHeight_dominatesShears F ha seed start)⟩

/-- The version for the maximum over all bounded independent frames. -/
theorem sectionQuartic_minimumMoment (K : Type) [Field K] [NumberField K] (n : ℕ)
    {A α η : ℝ} (hA : 1 ≤ A) (hα : 0 < α) (small : α < 1/4) (hη : 0 < η) :
    ∃ C A' : ℝ, 2 ≤ A' ∧ ∀ (F : Poly K (n+1)) (B D J : ℝ),
      F.IsHomogeneous 4 → F ≠ 0 → 1 ≤ B → coeffHeight F ≤ B^A → 1 ≤ J → 1 ≤ D → D ≤ A*B →
      (sectionWindow K (n+1) D J).Finite ∧ (∑ᶠ U ∈ sectionWindow K (n+1) D J, (fibreHeight F U A')^(-α)) ≤
        C*B^η*D^n*J^4*((coeffHeight F*J^4)^(-α)+J^(-9/16:ℝ)+J⁻¹) := by
  obtain ⟨C,a,ha,count⟩ := sectionQuartic_boundedShearMoment K n hA hα small hη
  exact ⟨C,a,by linarith,fun F B D J hom nf hB coeff hJ hD cutoff ↦
    count F B D J hom nf hB coeff hJ hD cutoff _ (fibreHeight_dominatesShears F ha)⟩

end DimensionGrowth
