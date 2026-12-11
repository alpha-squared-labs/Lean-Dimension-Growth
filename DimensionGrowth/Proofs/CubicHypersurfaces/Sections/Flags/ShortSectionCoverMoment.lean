/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.NegativeSectionMoment
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ShortSectionReduction

/-! The height-dependent term in the square of the auxiliary degree for the short sections in
dimensions five through seven. The sum ranges over the actual short sections, with both Plücker
height and first minimum varying. -/

public noncomputable section
open Module
namespace DimensionGrowth

/-- The first minimum of a positive-rank subspace, raised to its rank,
is bounded by its relative Plücker height uniformly in the subspace. -/
theorem firstMinimum_pow_le_planeHeight (K : Type) [Field K] [NumberField K] (n : ℕ)
    (lattice : Claim.latticeMinima := latticeMinima) :
    ∃ M ≥ (1:ℝ), ∀ U : Submodule K (Vec K n), 0 < finrank K U →
      (relMinimum U 1)^(finrank K U) ≤ M*planeHeight U := by
  obtain ⟨c,hc,minima⟩ := lattice K n
  refine ⟨c,hc,fun U rank ↦ ?_⟩
  have unit := relMinimum_one_le U (by decide : 1 ≤ 1) rank
  calc
    _ ≤ ∏ i : Fin (finrank K U), relMinimum U (i.val+1) := by
      simpa only [Fin.prod_const] using Finset.prod_le_prod₀ (s := Finset.univ)
        (fun _ _ ↦ zero_le_one.trans unit)
        (fun (i : Fin (finrank K U)) _ ↦ relMinimum_mono U (by omega) (by omega))
    _ ≤ _ := (minima U).2.1

private theorem coverMoment_binScale (m : ℕ) {B H D J R M : ℝ}
    (hB : 0 < B) (hH : 1 ≤ H) (hD : 1 ≤ D) (hJ : 1 ≤ J) (hM : 1 ≤ M)
    (cut : D ≤ R) (width : J^4 ≤ M*R) :
    let t := Real.sqrt 3
    let α := 1/(3*t)
    let p := 1-1/t
    (B/J)^t * (D^m*J^4*((H*J^3)^(-α)+J^(-3/4:ℝ)+J⁻¹)) ≤
      (3*M^p)*B^t*R^((m:ℝ)+p) := by
  dsimp only
  let t := Real.sqrt 3
  let α := 1/(3*t)
  let p := 1-1/t
  have root : 1 < t := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have pt : 0 < t := zero_lt_one.trans root
  have sq : t^2 = 3 := Real.sq_sqrt (by norm_num)
  have hα : 0 < α := by dsimp only [α]; positivity
  have hp : 0 ≤ p := by dsimp only [p]; linarith [(one_div_le_one_div_of_le zero_lt_one root.le)]
  have three : 3*α = 1/t := by dsimp only [α]; field_simp
  have small : 1/t ≤ 3/4 := (div_le_iff₀ pt).mpr (by nlinarith)
  have pj := zero_lt_one.trans_le hJ
  have pd := zero_lt_one.trans_le hD
  have pr := pd.trans_le cut
  have gain : (H*J^3)^(-α)+J^(-3/4:ℝ)+J⁻¹ ≤ 3*J^(-(1/t)) := by
    have first : (H*J^3)^(-α) ≤ J^(-(1/t)) := calc
      _ ≤ (J^3)^(-α) := Real.rpow_le_rpow_of_nonpos (pow_pos pj _) (le_mul_of_one_le_left (pow_nonneg pj.le _) hH)
        (neg_nonpos.mpr hα.le)
      _ = _ := by rw [← Real.rpow_natCast_mul pj.le]; congr 1; push_cast; linarith
    have second := Real.rpow_le_rpow_of_exponent_le hJ (show -3/4 ≤ -(1/t) by linarith)
    have third : J⁻¹ ≤ J^(-(1/t)) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hJ (by linarith)
    linarith
  have combine : J^4*J^(-(1/t))/J^t = (J^4)^p := by
    rw [← Real.rpow_natCast_mul pj.le, ← Real.rpow_ofNat J 4, ← Real.rpow_add pj, ← Real.rpow_sub pj]
    congr 1
    dsimp only [p]
    push_cast
    field_simp
    nlinarith
  change (B/J)^t * (D^m*J^4*((H*J^3)^(-α)+J^(-3/4:ℝ)+J⁻¹)) ≤ (3*M^p)*B^t*R^((m:ℝ)+p)
  calc
    _ ≤ (B/J)^t * (D^m*J^4*(3*J^(-(1/t)))) := by gcongr
    _ = (3*B^t)*(D^m*(J^4)^p) := by rw [← combine, Real.div_rpow hB.le pj.le]; ring
    _ ≤ (3*B^t)*(R^m*(M*R)^p) := by gcongr
    _ = _ := by rw [Real.mul_rpow (zero_le_one.trans hM) pr.le, Real.rpow_add pr, Real.rpow_natCast]; ring

/-- At any cutoff R ≤ A B the critical weighted term is
O(B^(√3+ε) R^(n-1/√3)) in n = m+1 variables. This holds for any
finite family of proper integral sections and any height dominating the
bounded shears of a prescribed minimum frame in each subspace. -/
theorem shortSection_coverWeightSum (K : Type) [Field K] [NumberField K] (m : ℕ)
    {A ε : ℝ} (hA : 1 ≤ A) (hε : 0 < ε) :
    ∃ C a : ℝ, 0 < C ∧ 2 ≤ a ∧ ∀ (F : Poly K (m+1)) (B R : ℝ),
      F.IsHomogeneous 3 → F ≠ 0 → 1 ≤ B → coeffHeight F ≤ B^A → 1 ≤ R → R ≤ A*B →
      ∀ h, dominatesSectionShears F a h → ∀ S : Finset (Submodule K (Vec K (m+1))),
      (∀ U ∈ S, finrank K U = 4 ∧ planeHeight U ≤ R ∧
        ∃ z : Fin 4 → Vec K (m+1), Submodule.span K (Set.range z) = U ∧ geoForm 3 (restricted F z)) →
      ∑ U ∈ S, (B/relMinimum U 1)^Real.sqrt 3 * (h U)^(-(1/(3*Real.sqrt 3))) ≤
        C*B^(Real.sqrt 3+ε)*R^((m:ℝ)+(1-1/Real.sqrt 3)) := by
  classical
  let t := Real.sqrt 3
  let α := 1/(3*t)
  let p := 1-1/t
  let θ := ε/3
  have root : 1 < t := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have pt : 0 < t := zero_lt_one.trans root
  have hα : 0 < α := by dsimp only [α]; positivity
  have small : α < 1/3 := by
    dsimp only [α]
    exact (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  obtain ⟨c, a, ha, moment⟩ := sectionCubic_boundedShearMoment K m hA hα small hθ
  obtain ⟨M, hM, minima⟩ := firstMinimum_pow_le_planeHeight K (m+1)
  let c₀ := max 1 c
  let l := 1/(θ*Real.log 2)+1
  let k := l*(M*A)^θ
  let v := 3*c₀*M^p
  have hc : 1 ≤ c₀ := le_max_left ..
  have pk : 0 < k := by dsimp only [k,l]; positivity
  have pv : 0 < v := by dsimp only [v]; positivity
  refine ⟨k^2*v, a, by positivity, ha, ?_⟩
  intro F B R hom nf hB coeff hR cutoff h dominates S members
  have pb := zero_lt_one.trans_le hB
  have pr := zero_lt_one.trans_le hR
  let H := M*R
  have hH : 1 ≤ H := one_le_mul_of_one_le_of_one_le hM hR
  have heights (U) (hU : U ∈ S) : 1 ≤ relMinimum U 1 ∧ (relMinimum U 1)^4 ≤ H := by
    obtain ⟨rank, ht, _⟩ := members U hU
    have unit := relMinimum_one_le U (by decide : 1 ≤ 1) (by omega)
    have bound := minima U (by omega)
    rw [rank] at bound
    exact ⟨unit, bound.trans (mul_le_mul_of_nonneg_left ht (zero_le_one.trans hM))⟩
  obtain ⟨b, low, high⟩ := exists_nat_pow_near hH (by norm_num : (1:ℝ) < 2)
  choose level lo hi using fun x : ℝ ↦ exists_nat_pow_near (le_max_left 1 x) (by norm_num : (1:ℝ) < 2)
  let idx (U : Submodule K (Vec K (m+1))) := (level (planeHeight U), level (relMinimum U 1))
  let range := Finset.range (b+1)
  let bins := range ×ˢ range
  let layer (j : ℕ × ℕ) := S.filter (fun U ↦ idx U = j)
  let W := v*B^(t+θ)*R^((m:ℝ)+p)
  let f (U : Submodule K (Vec K (m+1))) := (B/relMinimum U 1)^t * (h U)^(-α)
  have wpos : 0 ≤ W := by dsimp only [W]; positivity
  have within {x : ℝ} (unit : 1 ≤ x) (le : x ≤ H) : level x ∈ range := by
    apply Finset.mem_range.mpr
    by_contra! big
    exact high.not_ge ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) big).trans ((lo x).trans
      ((max_eq_right unit).le.trans le)))
  have index (U) (hU : U ∈ S) : idx U ∈ bins := by
    obtain ⟨unit, size⟩ := heights U hU
    exact Finset.mem_product.mpr ⟨within (Height.one_le_mulHeight _)
      ((members U hU).2.1.trans (le_mul_of_one_le_left pr.le hM)), within unit
      ((le_self_pow₀ unit (by decide : 4 ≠ 0)).trans size)⟩
  have per (j : ℕ × ℕ) (_ : j ∈ bins) : ∑ U ∈ layer j, f U ≤ W := by
    rcases (layer j).eq_empty_or_nonempty with empty | ⟨u, hu⟩
    · simpa only [empty, Finset.sum_empty] using wpos
    let D := (2:ℝ)^j.1
    let J := (2:ℝ)^j.2
    have hD : 1 ≤ D := one_le_pow₀ (by norm_num)
    have hJ : 1 ≤ J := one_le_pow₀ (by norm_num)
    have pj := zero_lt_one.trans_le hJ
    have member (U) (mem : U ∈ layer j) : U ∈ sections F D J := by
      obtain ⟨hs, hit⟩ := Finset.mem_filter.mp mem
      obtain ⟨rank, _, proper⟩ := members U hs
      have hd : level (planeHeight U) = j.1 := congrArg Prod.fst hit
      have hj : level (relMinimum U 1) = j.2 := congrArg Prod.snd hit
      have unit : 1 ≤ planeHeight U := Height.one_le_mulHeight _
      have um := (heights U hs).1
      exact ⟨rank, by simpa only [idx, max_eq_right unit, hd, D] using lo (planeHeight U),
        by simpa only [idx, max_eq_right unit, hd, D, pow_succ'] using (hi (planeHeight U)).le,
        by simpa only [idx, max_eq_right um, hj, J] using lo (relMinimum U 1),
        by simpa only [idx, max_eq_right um, hj, J, pow_succ'] using (hi (relMinimum U 1)).le, proper⟩
    have inu := (Finset.mem_filter.mp hu).1
    have cap := (member u hu).2.1.trans (members u inu).2.1
    have width := (pow_le_pow_left₀ pj.le (member u hu).2.2.2.1 4).trans (heights u inu).2
    let G := (coeffHeight F*J^3)^(-α)+J^(-3/4:ℝ)+J⁻¹
    have eqHeight : 1 ≤ coeffHeight F := Height.one_le_mulHeight _
    have pg : 0 ≤ G := by dsimp only [G]; positivity
    obtain ⟨finite, bound⟩ := moment F B D J hom nf hB coeff hJ hD (cap.trans cutoff) h dominates
    rw [finsum_mem_eq_finite_toFinset_sum _ finite] at bound
    have weight : ∑ U ∈ layer j, (h U)^(-α) ≤ c₀*B^θ*D^m*J^4*G := calc
      _ ≤ ∑ U ∈ finite.toFinset, (h U)^(-α) := Finset.sum_le_sum_of_subset_of_nonneg
        (fun U hu ↦ finite.mem_toFinset.mpr (member U hu))
        (fun U hu _ ↦ Real.rpow_nonneg (dominates U (finite.mem_toFinset.mp hu).1).1.le _)
      _ ≤ c*B^θ*D^m*J^4*G := bound
      _ ≤ _ := by gcongr; exact le_max_right ..
    have scale := coverMoment_binScale m pb eqHeight hD hJ hM cap width
    calc
      _ ≤ ∑ U ∈ layer j, (B/J)^t * (h U)^(-α) := by
        apply Finset.sum_le_sum
        intro U mem
        have bin := member U mem
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (div_nonneg pb.le
          (pj.trans_le bin.2.2.2.1).le) (div_le_div_of_nonneg_left pb.le pj bin.2.2.2.1) pt.le)
          (Real.rpow_nonneg (dominates U bin.1).1.le _)
      _ ≤ (B/J)^t * (c₀*B^θ*D^m*J^4*G) := by rw [← Finset.mul_sum]; gcongr
      _ = (c₀*B^θ)*((B/J)^t*(D^m*J^4*G)) := by ring
      _ ≤ (c₀*B^θ)*((3*M^p)*B^t*R^((m:ℝ)+p)) := mul_le_mul_of_nonneg_left scale (by positivity)
      _ = W := by dsimp only [W,v]; rw [Real.rpow_add pb]; ring
  have levels : (b:ℝ)+1 ≤ k*B^θ := calc
    _ ≤ l*H^θ := dyadicLevels_bound hH hθ low
    _ ≤ l*((M*A)*B)^θ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (zero_le_one.trans hH)
      ((mul_le_mul_of_nonneg_left cutoff (zero_le_one.trans hM)).trans_eq (mul_assoc ..).symm) hθ.le)
      (by dsimp only [l]; positivity)
    _ = _ := by rw [Real.mul_rpow (by positivity : 0 ≤ M*A) pb.le]; dsimp only [k]; ring
  change ∑ U ∈ S, f U ≤ _
  calc
    _ = ∑ j ∈ bins, ∑ U ∈ layer j, f U := (Finset.sum_fiberwise_of_maps_to index f).symm
    _ ≤ ∑ _j ∈ bins, W := Finset.sum_le_sum per
    _ = ((b:ℝ)+1)^2*W := by simp [bins,range,pow_two]
    _ ≤ (k*B^θ)^2*W := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) levels 2) wpos
    _ = (k^2*v)*B^(Real.sqrt 3+ε)*R^((m:ℝ)+(1-1/Real.sqrt 3)) := by
      rw [mul_pow, ← Real.rpow_mul_natCast pb.le]
      have loss : B^(θ*(2:ℕ))*B^(t+θ) = B^(t+ε) := by
        rw [← Real.rpow_add pb]; congr 1; dsimp only [θ]; push_cast; ring
      dsimp only [W]
      rw [← loss]
      ring

/-- The squared-degree weight at the fivefold, sixfold and sevenfold
flag cutoffs, including the nine-variable cutoff B^(5/8). -/
theorem shortSection_coverWeightAtCutoff (K : Type) [Field K] [NumberField K] (m : ℕ)
    (dims : m+1 = 7 ∨ m+1 = 8 ∨ m+1 = 9) {A ε : ℝ} (hA : 1 ≤ A) (hε : 0 < ε) :
    ∃ C a : ℝ, 0 < C ∧ 2 ≤ a ∧ ∀ (F : Poly K (m+1)) (B R : ℝ),
      F.IsHomogeneous 3 → F ≠ 0 → 1 ≤ B → coeffHeight F ≤ B^A → 1 ≤ R →
      R ≤ A*B^((m+1-4:ℝ)/m) →
      ∀ h, dominatesSectionShears F a h → ∀ S : Finset (Submodule K (Vec K (m+1))),
      (∀ U ∈ S, finrank K U = 4 ∧ planeHeight U ≤ R ∧
        ∃ z : Fin 4 → Vec K (m+1), Submodule.span K (Set.range z) = U ∧ geoForm 3 (restricted F z)) →
      ∑ U ∈ S, (B/relMinimum U 1)^Real.sqrt 3 * (h U)^(-(1/(3*Real.sqrt 3))) ≤
        C*B^((m+1-2:ℝ)+ε) := by
  let t := Real.sqrt 3
  let q := (m+1-4:ℝ)/m
  let g := (m:ℝ)+(1-1/t)
  have root : 1 < t := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hg : 0 ≤ g := by
    dsimp only [g]
    linarith [one_div_le_one_div_of_le zero_lt_one root.le, show 0 ≤ (m:ℝ) by positivity]
  have pm : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hq : q ≤ 1 := (div_le_iff₀ pm).mpr (by linarith)
  have exp : t+q*g < (m+1-2:ℝ) := by
    have h := (shortSection_exponents dims).1
    push_cast at h
    simpa only [t,q,g,add_sub_cancel_right,add_sub_assoc] using h
  obtain ⟨c,a,hc,ha,moment⟩ := shortSection_coverWeightSum K m hA hε
  refine ⟨c*A^g,a,by positivity,ha,?_⟩
  intro F B R hom nf hB height hR cap h dominates S members
  have pb := zero_lt_one.trans_le hB
  have cutoff := cap.trans (mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_exponent_le hB hq).trans_eq (Real.rpow_one B)) (zero_le_one.trans hA))
  calc
    _ ≤ c*B^(t+ε)*R^g := moment F B R hom nf hB height hR cutoff h dominates S members
    _ ≤ c*B^(t+ε)*(A*B^q)^g := by gcongr
    _ = (c*A^g)*B^(t+q*g+ε) := by
      rw [Real.mul_rpow (zero_le_one.trans hA) (Real.rpow_nonneg pb.le _), ← Real.rpow_mul pb.le,
        show t+q*g+ε = (t+ε)+q*g by ring, Real.rpow_add pb (t+ε)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hB (by linarith)) (by positivity)

end DimensionGrowth
