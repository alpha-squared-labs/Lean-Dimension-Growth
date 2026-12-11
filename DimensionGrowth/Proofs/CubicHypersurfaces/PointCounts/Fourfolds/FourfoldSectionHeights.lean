/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.BadSectionCharts
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.DualGrassmannCharts
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ScalarHeights
import Mathlib.Data.Set.Card.Arithmetic

/-! The global count of exceptional three-spaces of bounded relative
Plücker height in the cubic fourfold count. Only the smaller of the two normal minima is
grouped dyadically. The product bound controls the second width. -/

public noncomputable section
open Module
open scoped BigOperators
namespace DimensionGrowth

theorem dyadicLevels_bound {H η : ℝ} {m : ℕ} (hH : 1 ≤ H) (hη : 0 < η)
    (hm : (2 : ℝ)^m ≤ H) : (m:ℝ)+1 ≤ (1/(η*Real.log 2)+1)*H^η := by
  have lp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h := Real.log_le_log (by positivity : 0 < (2:ℝ)^m) hm
  rw [Real.log_pow] at h
  have le := h.trans (Real.log_le_rpow_div (zero_le_one.trans hH) hη)
  have scaled : (m : ℝ) ≤ H^η / (η*Real.log 2) := by
    apply (le_div_iff₀ (mul_pos hη lp)).mpr
    calc
      (m : ℝ)*(η*Real.log 2) = ((m:ℝ)*Real.log 2)*η := by ring
      _ ≤ _ := (le_div_iff₀ hη).mp le
  calc
    _ ≤ H^η / (η*Real.log 2) + H^η := add_le_add scaled (Real.one_le_rpow hH hη.le)
    _ = _ := by ring

private theorem rankTwoFrame {K : Type} [Field K] [NumberField K] (N : Submodule K (Vec K 6))
    (rank : finrank K N = 2) :
    ∃ z : Fin 2 → Vec K 6, LinearIndependent K z ∧ Submodule.span K (Set.range z) = N ∧
      ∀ i, z i ∈ integralBox K 6 (2 * relMinimum N (i.val+1)) := by
  obtain ⟨b, box⟩ := relativeMinimumBasis N
  let c := b.reindex (finCongr rank)
  refine ⟨fun i ↦ (c i : Vec K 6), c.linearIndependent.map' N.subtype N.ker_subtype,
    subspaceBasis_span c, fun i ↦ ?_⟩
  simpa only [c, Basis.reindex_apply, finCongr_symm, finCongr_apply, Fin.val_cast] using box ((finCongr rank).symm i)

/-- Any family meeting a uniform codimension-two condition on every
Grassmann chart has O(D^(5+η)) members of height at most D. -/
theorem grassmannCodimTwo_height_count (K : Type) [Field K] [NumberField K] (b : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ C ≥ (1 : ℝ), ∀ (T : Set (Submodule K (Vec K 6)))
      (Z : (Fin 4 ⊕ Fin 2 ≃ Fin 6) → Set (Vec (Alg K) 8)) (D : ℝ), 1 ≤ D →
      (∀ e, complexity (Z e) b ∧ dimAtMost (Z e) 6) →
      (∀ U ∈ T, finrank K U = 4 ∧ planeHeight U ≤ D) →
      (∀ U ∈ T, ∀ e W, (baseSpace U : Set _) = chartSection e W → W ∈ Z e) →
      CardBound T (C * D^(5+η)) := by
  classical
  obtain ⟨A, ha, count⟩ := grassmannTwoNormals_count K b
  obtain ⟨c, hc, minima⟩ := minimaProduct_le_planeHeight K 6
  let M := max 1 c
  let G := (1/(η*Real.log 2)+1) * A * 16^5
  have hM : 1 ≤ M := le_max_left ..
  refine ⟨max 1 (G*M^(5+η)), le_max_left .., ?_⟩
  intro T Z D hD charts heights cover
  let H := M*D
  have hH : 1 ≤ H := one_le_mul_of_one_le_of_one_le hM hD
  obtain ⟨m, low, high⟩ := exists_nat_pow_near hH (by norm_num : (1:ℝ) < 2)
  let t (i : Fin (m+1)) := (2:ℝ)^i.val
  let width (i : Fin (m+1)) : Fin 2 → ℝ := ![min (4*t i) (4*(H/t i)), 4*(H/t i)]
  let slice (i : Fin (m+1)) := {U | U ∈ T ∧ t i ≤ relMinimum (coordinateAnnihilator U) 1 ∧
    relMinimum (coordinateAnnihilator U) 1 < 2*t i}
  have prod (U) (hU : U ∈ T) :
      let N := coordinateAnnihilator U
      finrank K N = 2 ∧ 1 ≤ relMinimum N 1 ∧ relMinimum N 1 ≤ relMinimum N 2 ∧
      relMinimum N 1 * relMinimum N 2 ≤ H := by
    let N := coordinateAnnihilator U
    obtain ⟨rank, height⟩ := heights U hU
    have r : finrank K N = 2 := by have := coordinateAnnihilator_rank U; dsimp [N]; omega
    refine ⟨r, relMinimum_one_le N (by decide) (by omega), relMinimum_mono N (by decide) (by omega), ?_⟩
    have bound := minima N
    rw [r] at bound
    simp only [Fin.prod_univ_two, Fin.val_zero, Fin.val_one] at bound
    exact bound.trans ((mul_le_mul_of_nonneg_left ((coordinateAnnihilator_height U).trans_le height) hc).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (zero_le_one.trans hD)))
  have each (i : Fin (m+1)) : CardBound (slice i) (A * (16*H)^5) := by
    have unit : 1 ≤ t i := one_le_pow₀ (by norm_num)
    have pos : 0 < t i := zero_lt_one.trans_le unit
    have below : t i ≤ H := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : i.val ≤ m)).trans low
    have upper : 1 ≤ H / t i := (one_le_div pos).mpr below
    have h0 : 1 ≤ width i 0 := le_min (by linarith) (by linarith)
    have order : width i 0 ≤ width i 1 := min_le_right ..
    have widths : width i 0 * width i 1 ≤ 16*H := calc
      _ ≤ (4*t i) * (4*(H/t i)) := mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)
      _ = _ := by field_simp; ring
    apply (count (slice i) Z (width i) h0 order charts ?_ (fun U h ↦ cover U h.1)).weaken
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans h0)
        ((zero_le_one.trans h0).trans order)) widths 5) (zero_le_one.trans ha))
    rintro U ⟨hU, lo, hi⟩
    let N := coordinateAnnihilator U
    obtain ⟨r, one, ordered, budget⟩ := prod U hU
    obtain ⟨z, ind, span, box⟩ := rankTwoFrame N r
    have second : relMinimum N 2 ≤ H / t i := (le_div_iff₀ pos).mpr
      ((mul_le_mul_of_nonneg_left lo ((zero_le_one.trans one).trans ordered)).trans
        ((mul_comm ..).trans_le budget))
    have fits (j : Fin 2) : 2 * relMinimum N (j.val+1) ≤ width i j := by
      have first : relMinimum N 1 < 2*t i := hi
      have cmp : relMinimum N 1 ≤ relMinimum N 2 := ordered
      fin_cases j
      · change 2 * relMinimum N 1 ≤ min _ _
        apply le_min <;> linarith
      · change 2 * relMinimum N 2 ≤ 4*(H/t i)
        linarith
    exact ⟨z, ind, span, fun j ↦ ⟨(box j).1, fun l v ↦ ((box j).2 l v).trans (fits j)⟩⟩
  have covered : T ⊆ ⋃ i, slice i := by
    intro U hU
    obtain ⟨_, one, ord, budget⟩ := prod U hU
    obtain ⟨j, lj, hj⟩ := exists_nat_pow_near one (by norm_num : (1:ℝ) < 2)
    have le := lj.trans ((le_mul_of_one_le_right (zero_le_one.trans one) (one.trans ord)).trans budget)
    have jm : j < m+1 := by
      by_contra! ge
      exact high.not_ge ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ge).trans le)
    exact Set.mem_iUnion.mpr ⟨⟨j,jm⟩, hU, lj, by simpa only [t, pow_succ'] using hj⟩
  have fin := Set.finite_iUnion (fun i ↦ (each i).1)
  refine ⟨fin.subset covered, ?_⟩
  calc
    _ ≤ ((⋃ i, slice i).ncard : ℝ) := Nat.cast_le.mpr (Set.ncard_le_ncard covered fin)
    _ ≤ ∑ i, ((slice i).ncard : ℝ) := by exact_mod_cast Set.ncard_iUnion_le_of_fintype slice
    _ ≤ ∑ _i : Fin (m+1), A * (16*H)^5 := Finset.sum_le_sum fun i _ ↦ (each i).2
    _ = ((m:ℝ)+1) * (A * (16*H)^5) := by simp
    _ ≤ ((1/(η*Real.log 2)+1)*H^η) * (A * (16*H)^5) :=
      mul_le_mul_of_nonneg_right (dyadicLevels_bound hH hη low) (by positivity)
    _ = G * H^(5+η) := by
      rw [Real.rpow_add (zero_lt_one.trans_le hH)]
      norm_num [G, Real.rpow_ofNat]
      ring
    _ = (G * M^(5+η)) * D^(5+η) := by
      rw [show H = M*D from rfl, Real.mul_rpow (zero_le_one.trans hM) (zero_le_one.trans hD)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg (zero_le_one.trans hD) _)

/-- The height count of bad surface sections in the fourfold proof,
with one constant for all equations satisfying its geometric hypotheses. -/
theorem grassmannBadSurface_height_count (K : Type) [Field K] [NumberField K] (η : ℝ) (hη : 0 < η) :
    ∃ C ≥ (1 : ℝ), ∀ (F : Poly (Alg K) 6) (D : ℝ), F.IsHomogeneous 3 → Irreducible F →
      5 ≤ effective F → dimAtMost (singularCone F) 3 → 1 ≤ D →
      CardBound {U : Submodule K (Vec K 6) | finrank K U = 4 ∧ planeHeight U ≤ D ∧
        badSurfaceSection F (baseSpace U)} (C * D^(5+η)) := by
  obtain ⟨b, covers⟩ := badSurfaceChartCover
  obtain ⟨C, hc, count⟩ := grassmannCodimTwo_height_count K b η hη
  refine ⟨C, hc, ?_⟩
  intro F D hom irr essential sing hD
  choose Z complexity dim inc using fun e ↦ covers (Alg K) F e hom irr essential sing
  let T := {U : Submodule K (Vec K 6) | finrank K U = 4 ∧ planeHeight U ≤ D ∧ badSurfaceSection F (baseSpace U)}
  apply count T Z D hD (fun e ↦ ⟨complexity e, dim e⟩) (fun _ h ↦ ⟨h.1, h.2.1⟩)
  intro U hU e W eq
  exact inc e W (eq ▸ hU.2.2)

end DimensionGrowth
