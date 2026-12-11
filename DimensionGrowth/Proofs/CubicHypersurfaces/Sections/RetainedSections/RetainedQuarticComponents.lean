/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.RetainedSections.RetainedComponentCounts
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections

/-! The ordinary quartic estimate for the actual original component ideal
supplied by the auxiliary cut. This includes curves that split after base
change and curves with no point in the affine chart. -/

public noncomputable section
open Filter NumberField MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem retainedOriginalQuartic_count (bounds : Claim.otherPrimesGain) (K : Type) [Field K] [NumberField K]
    {η ζ : ℝ} (hη : 0 < η) (hζ : 0 ≤ ζ) (loss : 2*ζ ≤ 3/44) :
    ∃ C ≥ (1:ℝ), ∀ᶠ B : ℝ in atTop, ∀ (k : Type) [Field k] [Fintype k] (red : 𝓞 K →+* k),
    Function.Surjective red → (Fintype.card k).Prime →
    let P := ((RingHom.ker red).absNorm:ℝ)
    B^(9/22:ℝ) ≤ P → P ≤ 2*B^(9/22:ℝ) → ∀ (f : Poly (𝓞 K) 3) (r : Vec k 3),
    f.totalDegree = 3 → ordinaryCubicResidue (MvPolynomial.map red f) r →
    let Y := B^(3/22-ζ)
    (retainedClassPoints red f B Y r).Nonempty → ∀ (I : Ideal (Poly K 4)), IsProjectiveIdeal I →
    DimDegree I 1 4 → affineCubicClosure (MvPolynomial.map (algebraMap (𝓞 K) K) f) 1 0 ∈ I →
    CardBound (retainedComponentPoints red f B Y r I) (C*B^(31/352+ζ/4+η)) := by
  obtain ⟨C,hC,quartics⟩ := retainedOrdinaryQuartic_count bounds K η ζ hη hζ loss
  refine ⟨max 16 C,by exact (by norm_num : (1:ℝ) ≤ 16).trans (le_max_left ..),?_⟩
  filter_upwards [quartics,eventually_ge_atTop (1:ℝ)] with B count one
  intro k _ _ red sur hp P lo hi f r degree ordinary Y ne
  obtain ⟨a,ha⟩ := ne
  obtain ⟨smooth,short⟩ := retainedClass_gradient ha
  let ι := algebraMap k (Alg k)
  have test : ∀ v : Vec (Alg k) 3, v ≠ 0 → ∃ t : Alg k,
      eval (t • v + ι.comp red ∘ a) (MvPolynomial.map (ι.comp red) f) ≠ 0 := by
    simpa only [ordinaryCubicResidue,geometric,MvPolynomial.map_map,← ha.2,ι,RingHom.coe_comp,Function.comp_assoc] using ordinary
  obtain ⟨F,localCount⟩ := count k red sur hp lo hi f a degree.le ha.1.1.1 ha.1.1.2 smooth short test
  intro I prime dim inside
  let H := B^(31/352+ζ/4+η)
  have hH : 1 ≤ H := Real.one_le_rpow one (by linarith)
  have atleast : (16:ℝ) ≤ max 16 C * H := (le_max_left ..).trans
    (le_mul_of_one_le_right ((by norm_num : (0:ℝ) ≤ 16).trans (le_max_left ..)) hH)
  by_cases geom : primeGeometric I
  · let J := linearChangeIdeal F.projectiveCoordinates I
    obtain ⟨prJ,dimJ,geomJ,cubicJ,points⟩ := F.curveInFrame degree I 4 prime dim inside
    rcases (retainedComponentPoints red f B Y r I).eq_empty_or_nonempty with empty | ⟨x,hx⟩
    · rw [empty]
      exact ⟨Set.finite_empty,by simpa [H] using (by norm_num : (0:ℝ) ≤ 16).trans atleast⟩
    obtain ⟨z,atX⟩ := F.toOriginal_surjective (fun i ↦ (x i:K))
    have affine : X 0 ∉ J := by
      intro atInfinity
      have on := (points z).mpr (atX ▸ hx.2)
      exact one_ne_zero (by simpa only [aeval_X,Fin.cons_zero] using on _ atInfinity)
    have cost := localCount J prJ (geomJ geom) dimJ affine cubicJ
    have maps : Set.MapsTo (fun x : Vec (𝓞 K) 3 ↦ fun i ↦ (x i:K)) (retainedComponentPoints red f B Y r I)
        (residueZeroBox red f a B ∩ F.toOriginal '' {z | Fin.cons 1 z ∈ zeroLocus K J}) := by
      intro y hy
      refine ⟨⟨y,⟨hy.1.1.1.1,congrFun (hy.1.2.trans ha.2.symm),hy.1.1.1.2⟩,rfl⟩,?_⟩
      obtain ⟨w,atY⟩ := F.toOriginal_surjective (fun i ↦ (y i:K))
      exact ⟨w,(points w).mpr (atY ▸ hy.2),atY⟩
    exact (integralLifts_count maps cost).weaken (mul_le_mul_of_nonneg_right (le_max_right ..) (zero_le_one.trans hH))
  · have cap : CardBound (retainedComponentPoints red f B Y r I) ((4:ℝ)^2) :=
      integralLifts_count (fun _ hx ↦ hx.2) (nongeometricCurve_chartCount I prime dim geom)
    exact cap.weaken (by norm_num; exact atleast)

end DimensionGrowth
