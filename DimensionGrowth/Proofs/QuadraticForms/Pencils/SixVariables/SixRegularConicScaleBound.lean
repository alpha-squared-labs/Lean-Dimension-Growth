/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SixVariables.SixRegularConicAmplitude

/-! Normalization of the regular two-endpoint contribution for a
specified set of nonzero scalars and a fixed nonsquare twist. -/
public noncomputable section
open MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.SixRegularPencil
variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
  (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2) {F : Poly k 8}
  (hom : F.IsHomogeneous 3) (P : Pencil k 6) (reg : P.regular)
  (model : ∀ x t, eval (Fin.append x t) F = quad (P.matrix t) x + dot (fun i ↦ eval t (P.b i)) x + eval t P.C)
  (h w : Vec k 8) (S : Finset k) (d : k) (ns : ¬IsSquare d) (C : ℝ)
  (keep : ∀ U ∈ S, U ≠ 0)
  (bound : ∀ U ∈ S, ‖conicAverage U d (characterTerm ψ F P h w U)‖ ≤ C * residueSize k ^ 2)

include nt odd hom reg model ns keep bound in
/-- For each retained scalar, an upper bound of `C q²` on the two conic
traces contributes at most `(C+12) q³` with the two endpoint masks. -/
theorem regularScalesPiece_card_bound_of_conicAverage :
    ‖regularScalesPiece ψ F P h w S‖ ≤ (S.card : ℝ) * (C+12) * residueSize k ^ 3 := by
  let q := residueSize k
  have pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  let R := quadricZeroCentreRatios k
  let pair (U r : k) := regularPair ψ F P h w (U/(r*(1-r))) r
  let cover (U r : k) := openPair ψ F P h w (U/(r*(1-r))) r
  have each (U : k) (hu : U ∈ S) : ‖∑ r ∈ R, pair U r‖ ≤ (C+12)*q^5 := by
    have nu := keep U hu
    have normalize : (∑ r ∈ R, cover U r) = conicAverage U d (conicTerm ψ F P h w U) := by
      apply (eq_div_iff (by norm_num : (2:ℂ) ≠ 0)).mpr
      rw [mul_comm]
      exact openRatio_twoConics ψ nt odd F P h w nu d ns
    have total : (∑ r ∈ R, cover U r) = (Fintype.card k : ℂ)^3 * conicAverage U d (characterTerm ψ F P h w U) := by
      rw [normalize]
      simp only [conicAverage,conicTerm_eq_character ψ nt odd,mul_div_assoc',mul_sum,mul_add,mul_ite,mul_zero]
    have openBound : ‖∑ r ∈ R, cover U r‖ ≤ q^3 * (C*q^2) := by
      rw [total,norm_mul,norm_pow,Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_left (bound U hu) (pow_nonneg pos.le 3)
    have diff : ‖(∑ r ∈ R, cover U r) - (∑ r ∈ R, pair U r)‖ ≤ q*(12*q^4) := by
      rw [←sum_sub_distrib]
      apply (norm_sum_le ..).trans
      calc
        _ ≤ ∑ _r ∈ R, 12*q^4 := by
          apply sum_le_sum
          intro r hr
          obtain ⟨nr,no⟩ := (mem_filter.mp hr).2
          exact endpoint_error ψ nt odd hom P reg model h w _ r
            (div_ne_zero nu (mul_ne_zero nr (sub_ne_zero.mpr no.symm)))
        _ ≤ q*(12*q^4) := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr R.card_le_univ) (by positivity)
    have tri := norm_le_norm_sub_add (∑ r ∈ R, pair U r) (∑ r ∈ R, cover U r)
    rw [norm_sub_rev] at tri
    exact tri.trans ((add_le_add diff openBound).trans_eq (by ring))
  rw [regularScalesPiece,norm_mul,norm_pow,norm_inv,Complex.norm_natCast]
  have cap := (norm_sum_le ..).trans (sum_le_sum each)
  rw [sum_const,nsmul_eq_mul] at cap
  apply (mul_le_mul_of_nonneg_left cap (sq_nonneg q⁻¹)).trans_eq
  change q⁻¹^2 * ((S.card : ℝ) * ((C+12)*q^5)) = (S.card : ℝ)*(C+12)*q^3
  field_simp [pos.ne']

include nt odd hom reg model ns keep bound in
/-- Summing the regular scalars with a uniform conic estimate of `C q²`
costs at most `(C+12) q⁴` in the original normalized transform. -/
theorem regularScalesPiece_bound_of_conicAverage (hC : 0 ≤ C) :
    ‖regularScalesPiece ψ F P h w S‖ ≤ (C+12) * residueSize k ^ 4 := by
  have size : (S.card : ℝ) ≤ residueSize k := Nat.cast_le.mpr S.card_le_univ
  have pos : 0 ≤ residueSize k := Nat.cast_nonneg _
  calc
    _ ≤ (S.card : ℝ) * (C+12) * residueSize k ^ 3 :=
      regularScalesPiece_card_bound_of_conicAverage ψ nt odd hom P reg model h w S d ns C keep bound
    _ ≤ residueSize k * (C+12) * residueSize k ^ 3 := by gcongr
    _ = _ := by ring

end DimensionGrowth.SixRegularPencil
