/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.ShortSectionBadPoints
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.BadSectionCharts
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCodimension
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange

/-! All proper integral short sections in seven, eight and nine
variables. In SEC the exceptional original points must still be counted
at the same cutoff chosen by the flag construction. -/

@[expose] public noncomputable section
namespace DimensionGrowth

/-- The complete proper-section contribution of the short-section counts in dimensions five
through seven. Constants are uniform in the equation, including its projective coefficient height.
A normal cubic with at least five effective variables suffices. -/
theorem shortIntegralSections_of_curves (curveBounds : ProjectiveCurvePointBounds) (aux : Claim.surfaceAndConicCovers)
    (conics : Claim.residualConics) (surfaces : Claim.cubicSurfaces) (lines : Claim.lineCount)
    (geometry : Claim.ruledSurfaceGeometry) (K : Type) [Field K] [NumberField K] (n : ℕ)
    (dims : n = 7 ∨ n = 8 ∨ n = 9) {A ε : ℝ} (hA : 1 ≤ A) (hε : 0 < ε) :
    ∃ C > (0:ℝ), ∀ (F : Poly K n) (B R : ℝ), geoForm 3 F → ¬singularCodim F 1 → 5 ≤ effective F →
      2 ≤ B → 1 ≤ R → R ≤ A*B^(((n:ℝ)-4)/(n-1)) →
      CardBound {x ∈ atHeight (hypersurface F) B | shortIntegralSection F x.rep R} (C*B^((n:ℝ)-2+ε)) := by
  obtain ⟨s,rfl⟩ : ∃ s, n = (s+5)+1 := ⟨n-6,by omega⟩
  obtain ⟨b,cover⟩ := badSurfaceChartCover_general s
  obtain ⟨C,hC,count⟩ := shortIntegralSection_count_of_curves curveBounds aux conics surfaces lines geometry K (s+5) (s+2) b
    dims (by omega) hA hε
  refine ⟨C,hC,?_⟩
  intro F B R hf normal rank hB hR cap
  have geomRank : 5 ≤ effective (geometric F) := (effective_baseChange (E := Alg K) F) ▸ rank
  obtain ⟨c,pos,hc⟩ := cubic_singularCodim_exists hf
  have ne : c ≠ 1 := fun eq ↦ normal (eq ▸ hc)
  obtain ⟨v,dim,equation⟩ := hc
  have sing : dimAtMost (singularCone (geometric F)) ((s+3:ℕ):ℤ) := Or.inr ⟨v,dim,by omega⟩
  have charts : sectionChartCover (s := s+2) b
      {U ∈ properSectionsAtMost F R | badSurfaceSection (geometric F) (baseSpace U)} := by
    intro e
    obtain ⟨Z,comp,dimZ,inc⟩ := cover (Alg K) (geometric F) e (hf.1.map _) hf.2 geomRank sing
    exact ⟨Z,comp,dimZ,fun U h W chart ↦ inc W (chart ▸ h.2)⟩
  push_cast at cap ⊢
  simp only [add_sub_cancel_right] at cap
  simpa only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] using
    count F B R hf hB hR (by simpa only [Nat.cast_add,Nat.cast_ofNat] using cap) charts

theorem shortIntegralSections_at_cutoff (pub : Claim.publishedCounting) (aux : Claim.surfaceAndConicCovers)
    (conics : Claim.residualConics) (surfaces : Claim.cubicSurfaces) (lines : Claim.lineCount)
    (geometry : Claim.ruledSurfaceGeometry) (K : Type) [Field K] [NumberField K] (n : ℕ)
    (dims : n = 7 ∨ n = 8 ∨ n = 9) {A ε : ℝ} (hA : 1 ≤ A) (hε : 0 < ε) :
    ∃ C > (0:ℝ), ∀ (F : Poly K n) (B R : ℝ), geoForm 3 F → ¬singularCodim F 1 → 5 ≤ effective F →
      2 ≤ B → 1 ≤ R → R ≤ A*B^(((n:ℝ)-4)/(n-1)) →
      CardBound {x ∈ atHeight (hypersurface F) B | shortIntegralSection F x.rep R} (C*B^((n:ℝ)-2+ε)) :=
  shortIntegralSections_of_curves (projectiveCurvePointBounds_of_published pub) aux conics surfaces lines geometry K n dims hA hε

/-- The remaining flag assertion of SEC. The same A must work for
all original cubics and all B in the indicated dimension and field. -/
def shortFlagExceptionalEstimate : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (η : ℝ), n = 7 ∨ n = 8 → 0 < η →
    (n = 8 → ∀ (N : ℕ) (ε : ℝ), 0 < ε → varietyEstimate K N 3 (fun d ↦ d = 5) ε) →
    ∃ A C : ℝ, 1 ≤ A ∧ 0 < C ∧ ∀ (F : Poly K n) (B : ℝ), geoForm 3 F → ¬singularCodim F 1 →
      6 ≤ effective F → 2 ≤ B → CardBound
        {x ∈ atHeight (hypersurface F) B | ¬smallSurface F x.rep (A*B^(((n:ℝ)-4)/(n-1)))} (C*B^((n:ℝ)-2+η))

/-- Assemble SEC from the missing exceptional-point estimate; the
proper-section estimate accepts the constant supplied by those flags. -/
theorem shortFlags_of_curves_and_exceptions (curveBounds : ProjectiveCurvePointBounds) (aux : Claim.surfaceAndConicCovers)
    (conics : Claim.residualConics) (surfaces : Claim.cubicSurfaces) (lines : Claim.lineCount)
    (geometry : Claim.ruledSurfaceGeometry) (missed : shortFlagExceptionalEstimate) : Claim.shortFlags := by
  constructor
  case right =>
    intro K _ _ A η hA hη
    simpa only [Nat.cast_ofNat, show ((9:ℝ)-4)/(9-1) = 5/8 by norm_num, show (9:ℝ)-2=7 by norm_num] using
      shortIntegralSections_of_curves curveBounds aux conics surfaces lines geometry K 9 (by decide) hA hη
  intro K _ _ n η dims hη five
  obtain ⟨A,c,hA,hc,exceptions⟩ := missed K n η dims hη five
  obtain ⟨g,hg,sections⟩ := shortIntegralSections_of_curves curveBounds aux conics surfaces lines geometry K n
    (by omega) hA hη
  refine ⟨A,max c g,hA,hc.trans_le (le_max_left ..),?_⟩
  intro F B hf normal rank hB
  have unit : 1 ≤ B := by linarith
  have q : 0 ≤ ((n:ℝ)-4)/(n-1) := by
    rcases dims with rfl | rfl <;> norm_num
  have hR := one_le_mul_of_one_le_of_one_le hA (Real.one_le_rpow unit q)
  have pb : 0 ≤ B := zero_le_one.trans unit
  exact ⟨(exceptions F B hf normal rank hB).weaken (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg pb _)),
    (sections F B _ hf normal (by omega) hB hR le_rfl).weaken (mul_le_mul_of_nonneg_right (le_max_right ..)
      (Real.rpow_nonneg pb _))⟩

theorem shortFlags_of_exceptionalPoints (pub : Claim.publishedCounting) (aux : Claim.surfaceAndConicCovers)
    (conics : Claim.residualConics) (surfaces : Claim.cubicSurfaces) (lines : Claim.lineCount)
    (geometry : Claim.ruledSurfaceGeometry) (missed : shortFlagExceptionalEstimate) : Claim.shortFlags :=
  shortFlags_of_curves_and_exceptions (projectiveCurvePointBounds_of_published pub) aux conics surfaces lines geometry missed

end DimensionGrowth
