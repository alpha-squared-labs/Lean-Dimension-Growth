/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointRationalDirections
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointDiagonal

/-! The one-endpoint estimate for the four-output exceptional model
of `Claim.exceptionalFourOutputModel` on the open where its second normal coordinate is nonzero. -/
@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth.ExceptionalFour
variable {k : Type} [Field k]

/-- The four ordered output coordinates in the presentation of `Claim.exceptionalFourOutputModel`. -/
def output (t : Vec k 4) : Vec k 4 := ![t 0 ^ 2,t 1 ^ 2,t 1 * t 2,t 1 * t 3]

/-- Each output on the open determines both mixed coordinates once
the signs of the first two coordinates have been chosen. -/
theorem openFibre_four (v : Vec k 4) :
    let S := {t : Vec k 4 | t 1 ≠ 0 ∧ output t = v}
    S.Finite ∧ S.ncard ≤ 4 := by
  classical
  intro S
  rcases Set.eq_empty_or_nonempty S with empty | ⟨z,hz⟩
  · simp [empty]
  let sign (b : Bool) (a : k) := if b then a else -a
  let choose (b : Bool × Bool) : Vec k 4 :=
    ![sign b.1 (z 0),sign b.2 (z 1),v 2 / sign b.2 (z 1),v 3 / sign b.2 (z 1)]
  have sub : S ⊆ Set.range choose := by
    intro t ht
    have c := (ht.2 : output t = v).trans (hz.2 : output z = v).symm
    have first : t 0 ^ 2 = z 0 ^ 2 := congrFun c 0
    have second : t 1 ^ 2 = z 1 ^ 2 := congrFun c 1
    have signs {u w : k} (h : u^2 = w^2) : ∃ b : Bool, sign b w = u := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with same | opp
      · exact ⟨true,same.symm⟩
      · exact ⟨false,opp.symm⟩
    obtain ⟨a,ha⟩ := signs first
    obtain ⟨b,hb⟩ := signs second
    have third : t 1 * t 2 = v 2 := congrFun ht.2 2
    have fourth : t 1 * t 3 = v 3 := congrFun ht.2 3
    refine ⟨(a,b),?_⟩
    funext i
    fin_cases i
    · exact ha
    · exact hb
    · change v 2 / sign b (z 1) = t 2
      rw [hb,div_eq_iff ht.1,mul_comm,third]
    · change v 3 / sign b (z 1) = t 3
      rw [hb,div_eq_iff ht.1,mul_comm,fourth]
  have bound : (Set.range choose).ncard ≤ 4 := by
    simpa using (Set.ncard_image_le (f := choose) (s := Set.univ) Set.finite_univ)
  exact ⟨(Set.finite_range choose).subset sub,(Set.ncard_le_ncard sub (Set.finite_range choose)).trans bound⟩

/-- For each nonzero scalar, the remaining phase sum has at most four
terms for every frequency and any further restriction of the open. -/
theorem scalarSlice_bound [Fintype k] (O : Set (Vec k 4)) (openY : ∀ t ∈ O, t 1 ≠ 0)
    (G : Vec k 4 → k) (ψ : AddChar k ℂ) (v w : Vec k 4) (b : k) (bn : b ≠ 0) :
    ‖endpointScalarNormalSlice ψ O output G v w b‖ ≤ 4 := by
  classical
  let T := {t : Vec k 4 | t ∈ O ∧ b • output t + v = 0}
  have sub : T ⊆ {t : Vec k 4 | t 1 ≠ 0 ∧ output t = b⁻¹ • (-v)} := by
    rintro t ⟨inO,eq⟩
    have equal := add_eq_zero_iff_eq_neg.mp eq
    exact ⟨openY t inO,by rw [← equal,inv_smul_smul₀ bn]⟩
  have size := (Set.ncard_le_ncard sub (openFibre_four (b⁻¹ • (-v))).1).trans
    (openFibre_four (b⁻¹ • (-v))).2
  have bound := endpointPhaseSum_le_card ψ T (fun t ↦ b*G t+dot w t)
  have same : endpointScalarNormalSlice ψ O output G v w b =
      phaseSum ψ T (fun t ↦ b*G t+dot w t) := by
    unfold endpointScalarNormalSlice phaseSum
    apply Finset.sum_congr rfl
    intro t _
    by_cases yes : t ∈ O ∧ b • output t+v=0 <;> simp [T, yes]
  rw [same]
  exact bound.trans (show (T.ncard : ℝ) ≤ 4 by exact_mod_cast size)

/-- In a rational splitting of the four free directions, the original
normalized one-endpoint transform is bounded uniformly by `4q⁴`. -/
theorem original_bound [Fintype k] [DecidableEq k] (E : Endpoint k 8 4 4)
    (e : Vec k 8 ≃ₗ[k] (Vec k 4 × Vec k 4)) (O : Set (Vec k 4)) (openY : ∀ t ∈ O, t 1 ≠ 0)
    (G : Vec k 4 → k) (mask : ∀ a t, geomGrid E.openSet (e.symm (a,t)) ↔ t ∈ O)
    (form : ∀ a t, eval (e.symm (a,t)) E.F = dot a (output t) + G t)
    (ψ : AddChar k ℂ) (nontriv : ψ ≠ 1) (l : Vec k 8) :
    ‖E.original ψ 0 l false‖ ≤ 4 * residueSize k ^ 4 := by
  rw [rationalDirections_originalFormula E e O output G mask form ψ nontriv l,norm_mul,norm_div,norm_pow,Complex.norm_natCast]
  have slice : ‖∑ b : k, if b ≠ 0 then endpointScalarNormalSlice ψ O output G
      (normalCovector e l) (tangentCovector e l) b else 0‖ ≤ (Fintype.card k : ℝ)*4 := by
    refine (norm_sum_le ..).trans ?_
    calc
      _ ≤ ∑ _b : k, (4:ℝ) := by
        apply Finset.sum_le_sum
        intro b _
        by_cases bn : b ≠ 0
        · simpa only [ite_eq_left bn] using scalarSlice_bound O openY G ψ _ _ b bn
        · simp [bn]
      _ = _ := by simp
  refine (mul_le_mul_of_nonneg_left slice (by positivity)).trans_eq ?_
  have pos : (Fintype.card k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  change (Fintype.card k:ℝ)^4 / Fintype.card k * (Fintype.card k * 4) = 4 * (Fintype.card k:ℝ)^4
  field_simp

end DimensionGrowth.ExceptionalFour
