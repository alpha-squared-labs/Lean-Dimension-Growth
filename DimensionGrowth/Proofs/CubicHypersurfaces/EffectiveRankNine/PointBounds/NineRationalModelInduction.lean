/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilEffectivePresentation
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineQuotientCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineHeavySingularSpace
public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.BoxesAndGrid
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates

/-! The rational nine-variable model of the nine-variable fourth-moment argument in its original
number-field coordinates, with arbitrary vertex. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- All coefficients in the given presentation stay over the ground field
when passing to or from any full nine-variable quotient. -/
theorem nineRationalModel_presentation_iff {K : Type} [Field K] [CharZero K] {n : ℕ} (F : Poly K n) :
    (effective F = 9 ∧ ternaryBlock F 6 true) ↔
      ∃ G : Poly K 9, (effective G = 9 ∧ ternaryBlock G 6 true) ∧ presents F (fun x ↦ eval x G) := by
  have transfer {G : Poly K 9} (L : Vec K n →ₗ[K] Vec K 9) (onto : Function.Surjective L)
      (values : ∀ x, eval x F = eval (L x) G) (rank : effective G = 9) :
      ternaryBlock F 6 true ↔ ternaryBlock G 6 true := by
    have size : finrank K (Vec K 6 × Vec K 3) = 9 := by rw [finrank_prod, finrank_fin_fun, finrank_fin_fun]
    constructor
    · rintro ⟨A, b, C, sy, det, hb, hc, outputs, binary, model⟩
      exact ⟨A, b, C, sy, det, hb, hc, outputs, binary, (presents_effectiveQuotient_iff size L onto values rank _).mp model⟩
    · rintro ⟨A, b, C, sy, det, hb, hc, outputs, binary, model⟩
      exact ⟨A, b, C, sy, det, hb, hc, outputs, binary, (presents_effectiveQuotient_iff size L onto values rank _).mpr model⟩
  constructor
  · rintro ⟨rank, model⟩
    obtain ⟨G, L, onto, values⟩ := effective_presentation F rank
    have full := (surjectiveQuotient_effective L onto values).symm.trans rank
    exact ⟨G, ⟨full, (transfer L onto values full).mp model⟩, L, onto, values⟩
  · rintro ⟨G, ⟨rank, model⟩, L, onto, values⟩
    exact ⟨(surjectiveQuotient_effective L onto values).trans rank, (transfer L onto values rank).mpr model⟩

/-- The full arbitrary-vertex assertion follows from a low-coefficient,
short-free count in just ten, eleven and twelve original coordinates. -/
theorem nineRationalModel_of_smallAmbient (seven : Claim.cubicSevenfolds)
    (strong : Claim.strongCoefficientCutoff) (ind : Claim.fixedFamilyInduction)
    (small : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 10 ≤ n → n ≤ 12 →
      ∃ M ≥ (1 : ℝ), withEpsilon K n (fun F B ↦ effective F = 9 ∧ ternaryBlock F 6 true ∧
        coeffHeight F ≤ B^(19/25 : ℝ) ∧ shortFree F (M*B))) : Claim.nineVariableRationalModel := by
  intro K _ _ n
  let P (G : Poly K 9) := effective G = 9 ∧ ternaryBlock G 6 true
  let family (s : ℕ) (F : Poly K s) := ∃ G : Poly K 9, P G ∧ presents F (fun x ↦ eval x G)
  have initial : withEpsilon K 9 (fun _ _ ↦ True) := fun ε pos ↦ cubicEstimate_of_variety (d := 7) (seven K 8 ε pos)
  have start : withEpsilon K 9 (fun F _ ↦ family 9 F) := initial.monoFamily fun _ _ _ _ ↦ trivial
  have reduced (s : ℕ) (hs : 10 ≤ s) : ∃ M > (0 : ℝ),
      withEpsilon K s (fun F B ↦ family s F ∧ shortFree F (M*B)) := by
    have bound : ∃ M ≥ (1 : ℝ), withEpsilon K s (fun F B ↦ effective F = 9 ∧ ternaryBlock F 6 true ∧
        coeffHeight F ≤ B^(19/25 : ℝ) ∧ shortFree F (M*B)) := by
      by_cases few : s ≤ 12
      · exact small K s hs few
      obtain ⟨M, one, pts⟩ := nineVariable_largeAmbient_shortFree boxesAndGrid_proved K s (by omega)
      exact ⟨M, one, pts.monoFamily fun _ _ _ h ↦ ⟨h.1, h.2.2⟩⟩
    obtain ⟨M, one, pts⟩ := bound
    refine ⟨M, zero_lt_one.trans_le one, ((strong K s).union pts).monoFamily ?_⟩
    rintro F B geo ⟨model, free⟩
    by_cases high : B^(19/25 : ℝ) ≤ coeffHeight F
    · exact Or.inl ⟨by omega, high⟩
    obtain ⟨eff, forms⟩ := (nineRationalModel_presentation_iff F).mpr model
    exact Or.inr ⟨eff, forms, le_of_not_ge high, free⟩
  by_cases range : 9 ≤ n
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le range
    have all := ind K 9 0 P (by decide) (by simpa using start)
      (fun j _ ↦ reduced _ (by omega)) a (Nat.zero_le _)
    exact all.monoFamily fun F _ _ model ↦ (nineRationalModel_presentation_iff F).mp model
  intro ε _
  refine ⟨1, zero_lt_one, ?_⟩
  rintro F _ _ _ ⟨eff, _⟩
  have := effective_le_variables F
  omega

/-- In twelve coordinates the only remaining `Claim.nineVariableRationalModel` members have an actual
heavy quotient frame, whose Hessian is singular at every geometric point. -/
theorem nineRationalModel_of_twelveSingularHeavy (seven : Claim.cubicSevenfolds)
    (strong : Claim.strongCoefficientCutoff) (ind : Claim.fixedFamilyInduction)
    (lower : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 10 ≤ n → n ≤ 11 →
      ∃ M ≥ (1 : ℝ), withEpsilon K n (fun F B ↦ effective F = 9 ∧ ternaryBlock F 6 true ∧
        coeffHeight F ≤ B^(19/25 : ℝ) ∧ shortFree F (M*B)))
    (heavy : ∀ (K : Type) [Field K] [NumberField K] (A : ℝ), 1 < A →
      ∃ M ≥ (1 : ℝ), withEpsilon K 12 (fun F B ↦ effective F = 9 ∧ ternaryBlock F 6 true ∧
        coeffHeight F ≤ B^(19/25 : ℝ) ∧ shortFree F (M*B) ∧ nineHeavyQuotientFrame F A ∧
        ∀ x, (hessian (geometric F) x).rank ≤ 8)) : Claim.nineVariableRationalModel := by
  apply nineRationalModel_of_smallAmbient seven strong ind
  intro K _ _ n lo hi
  by_cases below : n ≤ 11
  · exact lower K n lo below
  obtain rfl : n = 12 := by omega
  obtain ⟨M, one, count⟩ := nineVariable_twelve_of_heavyFrames boxesAndGrid_proved K
    (fun F _ ↦ ternaryBlock F 6 true) (by
      intro A big
      obtain ⟨M, one, pts⟩ := heavy K A big
      refine ⟨M, one, pts.monoFamily ?_⟩
      rintro F B geo ⟨model, eff, low, free, frame⟩
      exact ⟨eff, model, low, free, frame, nineHeavyFrame_originalHessian geo eff frame⟩)
  exact ⟨M, one, count.monoFamily fun _ _ _ h ↦ ⟨h.2.1, h.1, h.2.2⟩⟩

end DimensionGrowth
