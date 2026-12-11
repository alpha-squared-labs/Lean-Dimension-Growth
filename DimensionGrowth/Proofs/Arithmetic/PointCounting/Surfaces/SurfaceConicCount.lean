/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum
public import DimensionGrowth.Statements.Arithmetic

/-! Conic components of the auxiliary intersection on one good cubic
surface. The Chow cutoff T suffices at the fourfold exponent 16/9. -/

public noncomputable section
namespace DimensionGrowth

/-- The union of at most M T^(7/8) smooth K-conics on a nonruled cubic surface contributes
O(T^(16/9)) points uniformly. Use the family bound of `Claim.residualConics` at low Chow height
and its individual point bound at high Chow height. -/
theorem surfaceCurveCover_conicPoints (conics : Claim.residualConics) (K : Type) [Field K] [NumberField K]
    (M : ℝ) (hM : 0 < M) : ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly K 4), geoForm 3 F → ¬ruled (geometric F) →
      ∀ T : ℝ, 2 ≤ T → ∀ S : Set (Set (Vec (Alg K) 4)), CardBound S (M*T^(7/8:ℝ)) →
        (∀ V ∈ S, smoothConic (K := K) V ∧ (∀ x ∈ V, MvPolynomial.eval x (geometric F) = 0) ∧
          ∃ Ψ : Poly K 6, chowConic V Ψ) →
        CardBound (atHeight {q : Point K 4 | ∃ V ∈ S, q ∈ descPoints V} T) (C*T^(16/9:ℝ)) := by
  classical
  let η : ℝ := 1/64
  have hη : 0 < η := by norm_num [η]
  obtain ⟨a, ha, point, count⟩ := conics K η hη
  refine ⟨2*a*a+2*M*a, by positivity, ?_⟩
  intro F hf nonruled T hT S bounded members
  have unit : 1 ≤ T := by linarith
  have pt := zero_lt_one.trans_le unit
  let low := {V ∈ S | ∃ Ψ : Poly K 6, chowConic V Ψ ∧ coeffHeight Ψ ≤ T}
  let high := S \ low
  let pts (U : Set (Set (Vec (Alg K) 4))) := atHeight {q : Point K 4 | ∃ V ∈ U, q ∈ descPoints V} T
  have allLow := count F hf nonruled T hT
  have lowN := allLow.subset (show low ⊆ _ from fun V h ↦ ⟨(members V h.1).1, (members V h.1).2.1, h.2⟩)
  have lowPts : CardBound (pts low) ((2*a*a)*T^(16/9:ℝ)) := by
    have each (V : low) : CardBound (atHeight (descPoints (K := K) V.val) T) (2*a*T^(1+η)) := by
      obtain ⟨Ψ, chow, _⟩ := V.property.2
      have saving := Real.rpow_le_one_of_one_le_of_nonpos (show 1 ≤ coeffHeight Ψ from Height.one_le_mulHeight _)
        (by norm_num : (-1/4:ℝ) ≤ 0)
      refine (point _ Ψ (members _ V.property.1).1 chow T hT).weaken ?_
      calc
        _ ≤ a*T^η*(2*T) := mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left saving pt.le]) (by positivity)
        _ = _ := by rw [Real.rpow_add pt, Real.rpow_one]; ring
    refine (cardBound_of_set_cover lowN (pts low) (fun V ↦ atHeight (descPoints (K := K) V.val) T)
      (by rintro q ⟨⟨V,hV,onV⟩,height⟩; exact ⟨⟨V,hV⟩,onV,height⟩) (by positivity) each).weaken ?_
    calc
      _ = (2*a*a)*T^((2/3+η)+(1+η)) := by rw [Real.rpow_add pt (2/3+η) (1+η)]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le unit (by norm_num [η])) (by positivity)
  have highPts : CardBound (pts high) ((2*M*a)*T^(16/9:ℝ)) := by
    have each (V : high) : CardBound (atHeight (descPoints (K := K) V.val) T) (2*a*T^(3/4+η)) := by
      obtain ⟨smooth, _, Ψ, chow⟩ := members _ V.property.1
      have big : T ≤ coeffHeight Ψ := le_of_not_ge (fun small ↦ V.property.2 ⟨V.property.1, Ψ, chow, small⟩)
      have saving := Real.rpow_le_rpow_of_nonpos pt big (by norm_num : (-1/4:ℝ) ≤ 0)
      have mul : T*T^(-1/4:ℝ) = T^(3/4:ℝ) := by
        nth_rw 1 [← Real.rpow_one T]; rw [← Real.rpow_add pt]; norm_num
      have cost := mul_le_mul_of_nonneg_left saving pt.le
      rw [mul] at cost
      refine (point _ Ψ smooth chow T hT).weaken ?_
      calc
        _ ≤ a*T^η*(2*T^(3/4:ℝ)) := mul_le_mul_of_nonneg_left (by linarith [Real.one_le_rpow unit (by norm_num : (0:ℝ) ≤ 3/4)]) (by positivity)
        _ = _ := by rw [Real.rpow_add pt (3/4) η]; ring
    refine (cardBound_of_set_cover (bounded.subset (show high ⊆ S from fun _ h ↦ h.1)) (pts high)
      (fun V ↦ atHeight (descPoints (K := K) V.val) T)
      (by rintro q ⟨⟨V,hV,onV⟩,height⟩; exact ⟨⟨V,hV⟩,onV,height⟩) (by positivity) each).weaken ?_
    calc
      _ = (2*M*a)*T^((7/8)+(3/4+η)) := by rw [Real.rpow_add pt (7/8) (3/4+η)]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le unit (by norm_num [η])) (by positivity)
  refine ((lowPts.union highPts).subset ?_).weaken (add_mul ..).symm.le
  rintro q ⟨⟨V, hV, inside⟩, ht⟩
  by_cases small : V ∈ low
  · exact Or.inl ⟨⟨V, small, inside⟩, ht⟩
  · exact Or.inr ⟨⟨V, ⟨hV,small⟩, inside⟩, ht⟩

end DimensionGrowth
