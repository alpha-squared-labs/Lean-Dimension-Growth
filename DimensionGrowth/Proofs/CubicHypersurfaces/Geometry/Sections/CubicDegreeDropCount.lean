/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.VaryingPlanePointCount
public import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.DegreeDropHeight

/-! The degree-drop row of the cubic table in the strong coefficient-height cutoff. Both possible positive
reduced degrees are counted at the same prime and physical box width. -/

public noncomputable section
open Filter MvPolynomial NumberField
namespace DimensionGrowth

theorem cubicDegreeDrop_pointCount (other : Claim.otherPrimesGain) (gain : Claim.localSmithGain)
    (K : Type) [Field K] [NumberField K] (A η : ℝ) (hA : 1 ≤ A) (hη : 0 < η) :
    ∀ᶠ B : ℝ in atTop, ∀ (g : Poly (𝓞 K) 2) (T : ℝ), 1 ≤ T → T ≤ B^A → g.totalDegree = 3 →
      Irreducible (geometric (map (algebraMap (𝓞 K) K) g)) →
      ∀ (k : Type) [Field k] [Fintype k] (red : 𝓞 K →+* k), Function.Surjective red → 5 < ringChar k →
      map red g ≠ 0 → 1 ≤ (map red g).totalDegree → (map red g).totalDegree ≤ 2 →
      let P : ℝ := (RingHom.ker red).absNorm
      P ≤ B^A → CardBound (zeroBox (map (algebraMap (𝓞 K) K) g) T)
        (32*B^η*max 1 (T^(1/3:ℝ)*P^(-1/6:ℝ))) := by
  have count (b : ℕ) (lo : 1 ≤ b) (hi : b ≤ 2) :=
    varyingPlaneCurve_degreeDrop other gain K (e := 3) (b := b) (by decide) (by decide) lo (by omega) A η hA hη
  filter_upwards [eventually_ge_atTop (1:ℝ),count 1 (by decide) (by decide),count 2 (by decide) (by decide)]
    with B hB first second
  intro g T hT width deg irr k _ _ red sur ch nz lo hi P cap
  let b := (map red g).totalDegree
  let M := weightedCoefficientHeight g T
  let p := RingHom.ker red
  let : p.IsMaximal := RingHom.ker_isMaximal_of_surjective red sur
  have one : 1 ≤ P := by
    change (1:ℝ) ≤ (p.absNorm:ℝ)
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp (NeZero.ne p)))
  have pos := zero_lt_one.trans_le one
  have height : P ≤ M := degreeDrop_le_weightedHeight g red sur nz (by omega) T
  have localBound : CardBound (zeroBox (map (algebraMap (𝓞 K) K) g) T)
      (32*B^η*max 1 (T^(1/3:ℝ)*M^(-1/9:ℝ)*P^(-((3:ℝ)-b)/(b*9)))) := by
    have cases : b = 1 ∨ b = 2 := by dsimp [b]; omega
    rcases cases with h | h
    · simpa only [h,Nat.cast_one,Nat.cast_ofNat,show (3:ℝ)^2=9 by norm_num] using
        first g T hT width deg irr k red sur ch h cap
    · simpa only [h,Nat.cast_ofNat,show (3:ℝ)^2=9 by norm_num] using
        second g T hT width deg irr k red sur ch h cap
  have power : -((3:ℝ)-b)/(b*9) ≤ -1/18 := by
    have cases : b = 1 ∨ b = 2 := by dsimp [b]; omega
    rcases cases with h | h <;> rw [h] <;> norm_num
  apply localBound.weaken
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply max_le_max_left
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (zero_le_one.trans hT) _)
  calc
    _ ≤ P^(-1/9:ℝ)*P^(-1/18:ℝ) := mul_le_mul
      (Real.rpow_le_rpow_of_nonpos pos height (by norm_num))
      (Real.rpow_le_rpow_of_exponent_le one power) (Real.rpow_nonneg pos.le _) (Real.rpow_nonneg pos.le _)
    _ = _ := by rw [← Real.rpow_add pos]; norm_num

/-- The local Taylor restriction may initially be given as a second equation.
A proper cut costs at most nine points. Otherwise it is the same cubic up
to a scalar, with its integral model already primitive at the chosen prime. -/
theorem cubicDegreeDrop_intersection (other : Claim.otherPrimesGain) (gain : Claim.localSmithGain)
    (K : Type) [Field K] [NumberField K] (A η : ℝ) (hA : 1 ≤ A) (hη : 0 < η) :
    ∀ᶠ B : ℝ in atTop, ∀ (q : Poly K 2) (H : Poly (𝓞 K) 2) (T : ℝ), 1 ≤ T → T ≤ B^A →
      q.totalDegree = 3 → Irreducible (geometric q) → H.totalDegree ≤ 3 →
      ∀ (k : Type) [Field k] [Fintype k] (red : 𝓞 K →+* k), Function.Surjective red → 5 < ringChar k →
      1 ≤ (map red H).totalDegree → (map red H).totalDegree ≤ 2 →
      let P : ℝ := (RingHom.ker red).absNorm
      P ≤ B^A → CardBound (zeroBox q T ∩ zeroBox (map (algebraMap (𝓞 K) K) H) T)
        (32*B^η*max 1 (T^(1/3:ℝ)*P^(-1/6:ℝ))) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),cubicDegreeDrop_pointCount other gain K A η hA hη]
    with B one count
  intro q H T hT cap dq iq degree k _ _ red sur ch lo hi P pc
  let φ := algebraMap (𝓞 K) K
  let h := map φ H
  have prim : map red H ≠ 0 := fun z ↦ by simp [z] at lo
  have nz : H ≠ 0 := fun z ↦ prim (by simp [z])
  have nh : h ≠ 0 := (map_ne_zero_iff _ (map_injective _ RingOfIntegers.coe_injective)).mpr nz
  have dh : h.totalDegree = H.totalDegree := by simp only [h,φ,totalDegree,support_map_of_injective H RingOfIntegers.coe_injective]
  by_cases dvd : q ∣ h
  · obtain ⟨s,eq⟩ := dvd
    have ns : s ≠ 0 := fun z ↦ nh (by simp [eq,z])
    have total := totalDegree_mul_of_isDomain (irreducible_of_geometric iq).ne_zero ns
    rw [← eq,dq] at total
    have ds : s.totalDegree = 0 := by omega
    have dH : H.totalDegree = 3 := by omega
    obtain ⟨c,rfl⟩ : ∃ c, s = C c := ⟨_,totalDegree_eq_zero_iff_eq_C.mp ds⟩
    have nc : c ≠ 0 := fun z ↦ ns (z ▸ map_zero _)
    have irr : Irreducible (geometric h) := by
      have model : geometric h = C (algebraMap K (Alg K) c)*geometric q := by simp [eq,geometric,mul_comm]
      exact model ▸ (irreducible_isUnit_mul (((map_ne_zero _).mpr nc).isUnit.map C)).mpr iq
    obtain ⟨fin,bound⟩ := count H T hT cap dH irr k red sur ch prim lo hi pc
    exact ⟨fin.subset Set.inter_subset_right,(Nat.cast_le.mpr (Set.ncard_le_ncard Set.inter_subset_right fin)).trans bound⟩
  · let S := zeroBox q T ∩ zeroBox h T
    have fin : S.Finite := (zeroBox_finite q T hT).subset Set.inter_subset_left
    have bound := affinePlaneIntersection_card q h (irreducible_of_geometric iq) dvd fin.toFinset
      (fun x hx ↦ ⟨(fin.mem_toFinset.mp hx).1.2,(fin.mem_toFinset.mp hx).2.2⟩)
    rw [← Set.ncard_eq_toFinset_card S fin,dq,dh] at bound
    have nine : (S.ncard:ℝ) ≤ 9 := by exact_mod_cast (show S.ncard ≤ 9 by omega)
    have lower := one_le_mul_of_one_le_of_one_le (Real.one_le_rpow one hη.le)
      (le_max_left 1 (T^(1/3:ℝ)*P^(-1/6:ℝ)))
    exact ⟨fin,nine.trans (by linarith only [lower])⟩

theorem cubicDegreeDrop_scales {B T P L ζ : ℝ} (one : 1 ≤ B) (scale : 1 ≤ L) (loss : 0 ≤ ζ)
    (width : 0 ≤ T) (cap : T ≤ L*B^(5/11+ζ)) (norm : B^(9/22:ℝ) ≤ P) :
    max 1 (T^(1/3:ℝ)*P^(-1/6:ℝ)) ≤ L*B^(1/12+ζ/3) := by
  have bp := zero_lt_one.trans_le one
  have lp := zero_lt_one.trans_le scale
  apply max_le (one_le_mul_of_one_le_of_one_le scale (Real.one_le_rpow one (by linarith)))
  calc
    _ ≤ (L*B^(5/11+ζ))^(1/3:ℝ)*(B^(9/22:ℝ))^(-1/6:ℝ) := mul_le_mul
      (Real.rpow_le_rpow width cap (by norm_num))
      (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos bp _) norm (by norm_num))
      (Real.rpow_nonneg ((Real.rpow_nonneg bp.le _).trans norm) _) (by positivity)
    _ = L^(1/3:ℝ)*B^(1/12+ζ/3) := by
      rw [Real.mul_rpow lp.le (Real.rpow_nonneg bp.le _),← Real.rpow_mul bp.le,← Real.rpow_mul bp.le,
        mul_assoc,← Real.rpow_add bp]
      congr 2
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by simpa using Real.rpow_le_rpow_of_exponent_le scale (by norm_num : (1/3:ℝ) ≤ 1)) (Real.rpow_nonneg bp.le _)

end DimensionGrowth
