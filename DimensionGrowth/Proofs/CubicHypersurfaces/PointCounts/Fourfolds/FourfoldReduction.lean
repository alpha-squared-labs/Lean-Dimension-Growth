/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fourfolds.FourfoldBadSections
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCodimension
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ComplementaryHeights

/-! Reduction of the fourfold theorem to the good short sections in
the good-section bound, with all exceptional sections and original heights accounted for. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

def goodFourfoldSectionEstimate : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (A ε : ℝ), 1 ≤ A → 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly K 6), geoForm 3 F →
      5 ≤ effective F → dimAtMost (singularCone (geometric F)) 3 →
      ∀ B D : ℝ, 2 ≤ B → 1 ≤ D → D^5 ≤ A*B^2 →
      CardBound (atHeight {q ∈ hypersurface F | ∃ U : Submodule K (Vec K 6), finrank K U = 4 ∧
        planeHeight U ≤ D ∧ ¬badSurfaceSection (geometric F) (baseSpace U) ∧ q ∈ linearPoints U} B)
        (C*B^(4+ε))

theorem fourfoldHypersurface_of_surfaceBounds (surfaces : EmbeddedSurfacePointBounds)
    (good : goodFourfoldSectionEstimate) (K : Type) [Field K] [NumberField K] :
    withEpsilon K 6 (fun F _ ↦ 5 ≤ effective F ∧ dimAtMost (singularCone (geometric F)) 3) := by
  intro ε hε
  obtain ⟨c, hc, through⟩ := shortSectionThroughPoint K 5 2 (by decide)
  let A := max 1 c
  have hA : 1 ≤ A := le_max_left ..
  obtain ⟨E, hE, bad⟩ := cubicFourfold_badSectionPoints_of_surfaces surfaces K A ε hA hε
  obtain ⟨G, hG, regular⟩ := good K A ε hA hε
  refine ⟨E+G, add_pos hE hG, ?_⟩
  intro F hf B hb hF
  let D := (A*B^2)^((5:ℝ)⁻¹)
  have hB : 1 ≤ B := by linarith
  have base : 1 ≤ A*B^2 := one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hB)
  have hD : 1 ≤ D := Real.one_le_rpow base (by norm_num)
  have power : D^5 = A*B^2 := Real.rpow_inv_natCast_pow (zero_le_one.trans base) (by decide)
  have rank : 5 ≤ effective (geometric F) := (effective_baseChange (E := Alg K) F).symm ▸ hF.1
  have first := bad (geometric F) (hf.1.map _) hf.2 rank hF.2 B D hb hD power.le
  have both := first.union (regular F hf hF.1 hF.2 B D hb hD power.le)
  refine (both.subset ?_).weaken (le_of_eq (by norm_num; ring))
  rintro q ⟨onF, height⟩
  obtain ⟨U, inside, dim, short⟩ := through q.rep q.rep_ne_zero
  have hr : Height.mulHeight q.rep = q.mulHeight := by
    simpa only [Projectivization.mulHeight_mk] using congrArg Projectivization.mulHeight q.mk_rep
  have cap : planeHeight U ≤ D := le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (zero_le_one.trans hD)
    (short.trans ((mul_le_mul (le_max_right ..) (pow_le_pow_left₀ (Height.mulHeight_pos _).le
      (hr.trans_le height) 2) (sq_nonneg _) (zero_le_one.trans hA)).trans_eq power.symm))
  have r : finrank K U = 4 := by omega
  by_cases test : badSurfaceSection (geometric F) (baseSpace U)
  · let ι := algebraMap K (Alg K)
    have val : eval (extendVec ι q.rep) (geometric F) = 0 :=
      (MvPolynomial.map_eval ι q.rep F).symm.trans ((congrArg ι onF).trans (map_zero ι))
    exact Or.inl ⟨⟨val, U, r, cap, test, inside⟩, height⟩
  · exact Or.inr ⟨⟨onF, U, r, cap, test, inside⟩, height⟩

theorem fourfoldHypersurface_of_goodSections (desc : Claim.conjugateIntersection) (proj : Claim.finiteProjection)
    (cubic : Claim.cubicSurfaces) (quad : Claim.quadrics) (pub : Claim.publishedCounting)
    (good : goodFourfoldSectionEstimate) (K : Type) [Field K] [NumberField K] :
    withEpsilon K 6 (fun F _ ↦ 5 ≤ effective F ∧ dimAtMost (singularCone (geometric F)) 3) :=
  fourfoldHypersurface_of_surfaceBounds (embeddedSurfacePointBounds_of_published desc proj cubic quad pub) good K

/-- The good-section estimate gives the cubic fourfold count in every embedding using the
estimates for nonnormal cubics, low effective rank and cubic surfaces, together with finite
projection. -/
theorem cubicFourfolds_of_surfaceBounds (desc : Claim.conjugateIntersection) (proj : Claim.finiteProjection)
    (nonnormal : Claim.nonnormalOrPlaneCubicBase) (cones : Claim.surfaceBase)
    (surfaces : EmbeddedSurfacePointBounds)
    (good : goodFourfoldSectionEstimate) : Claim.cubicFourfolds := by
  intro K _ _ N ε hε
  have regular := fourfoldHypersurface_of_surfaceBounds surfaces good K
  have all : withEpsilon K 6 (fun _ _ ↦ True) := by
    apply ((nonnormal K 6).union ((cones K 6).union regular)).monoFamily
    intro F B hf _
    obtain ⟨c, pos, codim⟩ := cubic_singularCodim_exists hf
    by_cases one : c = 1
    · exact Or.inl ⟨by decide, Or.inl (one ▸ codim)⟩
    by_cases low : effective F ≤ 4
    · exact Or.inr (Or.inl ⟨by decide, low⟩)
    obtain ⟨e, eq, sum⟩ := codim
    refine Or.inr (Or.inr ⟨by omega, dimAtMost_of_affineDim_le (d := 3) _ (eq.le.trans ?_)⟩)
    exact_mod_cast (show e ≤ 3 by omega)
  obtain ⟨H, hH, hy⟩ := all ε hε
  obtain ⟨C, hC, result⟩ := projectiveBound_of_projection proj desc K N 4 3 (by decide) ε hε
    ⟨H, hH, fun F hf B hb ↦ by
      simpa only [Nat.cast_ofNat, show (6:ℝ)-2 = 4 by norm_num] using hy F hf B hb trivial⟩
  refine ⟨C, hC, ?_⟩
  rintro I d prime degree rfl
  exact result I prime degree

theorem cubicFourfolds_of_goodSections (desc : Claim.conjugateIntersection) (proj : Claim.finiteProjection)
    (nonnormal : Claim.nonnormalOrPlaneCubicBase) (cones : Claim.surfaceBase)
    (cubic : Claim.cubicSurfaces) (quad : Claim.quadrics) (pub : Claim.publishedCounting)
    (good : goodFourfoldSectionEstimate) : Claim.cubicFourfolds :=
  cubicFourfolds_of_surfaceBounds desc proj nonnormal cones (embeddedSurfacePointBounds_of_published desc proj cubic quad pub) good

end DimensionGrowth
