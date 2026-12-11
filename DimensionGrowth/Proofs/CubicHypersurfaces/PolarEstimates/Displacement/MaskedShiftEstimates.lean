/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedShiftPrime
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.ShiftExceptionalMass
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections

/-! At the same prime chosen by the raw congruence count,
the diagonal and all discarded nonzero displacements can be estimated
on the actual support used in the two-prime finite inequality. -/

public noncomputable section
open NumberField Module MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth

/-- Unweighted diagonal majorant on the fixed widened original grid. -/
theorem physicalShift_diagonalGrid {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Poly (𝓞 K) n) (J : Ideal (𝓞 K)) {B W Q c : ℝ} (hb : 1≤B) (hw : 1≤W)
    (qo : 1≤Q) (logOne : 1≤Real.log Q) (normLe : Q≤J.absNorm)
    (raw : CardBound {x∈physicalShiftBox K n (W*B) | eval x F∈J} (c*B^n*Real.log Q/Q)) :
    ∃ S : Finset (Vec (𝓞 K) n), (∀ x, (fun i ↦ (x i:K))∈integralBox K n (W*B) → x∈S) ∧
      ((S.filter (fun x ↦ eval x F∈J)).card:ℝ) + S.card*((J.absNorm:ℝ)⁻¹)^2 ≤
        (c+((3:ℝ)^finrank ℚ K*W)^n)*B^n*Real.log Q/Q := by
  let D := ((3:ℝ)^finrank ℚ K*W)^n
  have pq := zero_lt_one.trans_le qo
  have box : CardBound (physicalShiftBox K n (W*B)) (D*B^n) := by
    simpa only [D,←mul_assoc,mul_pow] using physicalShiftBox_bound K n (one_le_mul_of_one_le_of_one_le hw hb)
  let S := box.1.toFinset
  refine ⟨S,fun x hit ↦ box.1.mem_toFinset.mpr hit,?_⟩
  have count := raw.2
  have same : {x∈physicalShiftBox K n (W*B) | eval x F∈J} = (S.filter (fun x ↦ eval x F∈J) : Set _) := by
    ext; simp [S]
  rw [same,Set.ncard_coe_finset] at count
  have size : (S.card:ℝ)≤D*B^n := by simpa only [S,←Set.ncard_eq_toFinset_card] using box.2
  have inv : ((J.absNorm:ℝ)⁻¹)^2 ≤ Real.log Q/Q := by
    have ji : (J.absNorm:ℝ)⁻¹ ≤ Q⁻¹ := inv_anti₀ pq normLe
    have j1 : (J.absNorm:ℝ)⁻¹ ≤ 1 := ji.trans ((inv_le_one₀ pq).mpr qo)
    calc _ ≤ (J.absNorm:ℝ)⁻¹ := by rw [pow_two]; exact mul_le_of_le_one_right (by positivity) j1
         _ ≤ 1*Q⁻¹ := ji.trans_eq (one_mul _).symm
         _ ≤ _ := by rw [div_eq_mul_inv]; gcongr
  exact (add_le_add count (mul_le_mul size inv (sq_nonneg _) (by dsimp [D]; positivity))).trans_eq (by dsimp [D]; ring)

/-- The raw congruence certificate bounds the diagonal for every pair of
masks and cutoffs obeying the stated common envelope, at its own prime. -/
theorem maskedShiftPair_diagonal_of_raw {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Poly (𝓞 K) n) (J : Ideal (𝓞 K)) {B W Q c M : ℝ} (hb : 1≤B) (hw : 1≤W)
    (qo : 1≤Q) (logOne : 1≤Real.log Q) (normLe : Q≤J.absNorm) (hm : 0≤M)
    (raw : CardBound {x∈physicalShiftBox K n (W*B) | eval x F∈J} (c*B^n*Real.log Q/Q))
    (u v : Vec (𝓞 K) n →₀ ℝ) (support : ∀ x∈v.support, (fun i ↦ (x i:K))∈integralBox K n (W*B))
    (hu : ∀ x, |u x|≤M*|integralCentered F J x|) (hv : ∀ x, |v x|≤M*|integralCentered F J x|) :
    |finiteShiftPair u v 0| ≤ (M^2*(c+((3:ℝ)^finrank ℚ K*W)^n))*B^n*Real.log Q/Q := by
  obtain ⟨S,cover,diag⟩ := physicalShift_diagonalGrid F J hb hw qo logOne normLe raw
  apply (finiteShiftPair_diagonal_counts F J u v S (fun x hx ↦ cover x (support x hx)) hm hu hv).trans
  exact (mul_le_mul_of_nonneg_left diag (sq_nonneg M)).trans_eq (by ring)

/-- Normalized sum on any finite collection of actual nonzero discarded
differences. The bound applies to the two-prime difference set itself. -/
theorem maskedShiftPair_exceptional_mass {K : Type} [Field K] [NumberField K] {n : ℕ}
    {B L Q c k : ℝ} (bpos : 0<B) (lpos : 0<L) (qpos : 0<Q) (kp : 0≤k)
    (I J : Ideal (𝓞 K)) (D : Submodule K (Vec K n)) (u v : Vec (𝓞 K) n →₀ ℝ)
    (actual : CardBound {h ∈ shiftPool (K := K) n I B | (fun i ↦ (h i:K))∈D} (c*L))
    (falseMem : CardBound {h ∈ shiftPool (K := K) n I B | (fun i ↦ (h i:K))∉D ∧ inReduction D J h}
      (c*L^n*Real.log Q/Q))
    (H : Finset (Vec (𝓞 K) n)) (discard : ∀ h∈H, h∈shiftPool (K := K) n I B ∧ h≠0 ∧ inReduction D J h)
    (single : ∀ h∈H, |finiteShiftPair u v h|≤k*B^((n:ℝ)-2)) :
    L^(-(n:ℤ))*(∑ h∈H, |finiteShiftPair u v h|) ≤
      (c*k)*B^((n:ℝ)-2)*(L^(1-(n:ℝ))+Real.log Q/Q) := by
  have count : CardBound (H : Set _) (c*L+c*L^n*Real.log Q/Q) := (actual.union falseMem).subset (by
    intro h hh
    obtain ⟨inPool,_,reduced⟩ := discard h hh
    by_cases inside : (fun i ↦ (h i:K))∈D
    · exact Or.inl ⟨inPool,inside⟩
    · exact Or.inr ⟨inPool,inside,reduced⟩)
  have size := count.2
  rw [Set.ncard_coe_finset] at size
  have each : (∑ h∈H, |finiteShiftPair u v h|) ≤ (H.card:ℝ)*(k*B^((n:ℝ)-2)) := by
    simpa using Finset.sum_le_sum (s:=H) single
  have width : L^(1-(n:ℝ))=L/L^n := by rw [Real.rpow_sub lpos,Real.rpow_one,Real.rpow_natCast]
  rw [zpow_neg,zpow_natCast,width]
  calc
    _ ≤ (L^n)⁻¹*((c*L+c*L^n*Real.log Q/Q)*(k*B^((n:ℝ)-2))) :=
      mul_le_mul_of_nonneg_left (each.trans (mul_le_mul_of_nonneg_right size (by positivity))) (by positivity)
    _ = _ := by field_simp

end DimensionGrowth
