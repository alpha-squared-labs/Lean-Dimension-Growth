/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.AffinePlaneBezout
public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.WeightedHeightScaling
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicReconstruction
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicHeights

/-! Reconstruction on the original affine box for the strong coefficient-height cutoff.
An independent equation cuts out at most e² points, for every degree e.
Otherwise the evaluation minors give a proportional integral equation
with polynomially bounded coefficients. -/

public noncomputable section
open MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth

theorem planeCurve_boxModel (K : Type) [Field K] [NumberField K] (e : ℕ) (A : ℝ) :
    ∃ E ≥ max 1 A, ∀ (B T : ℝ), 2 ≤ B → 1 ≤ T → T ≤ B^A → ∀ f : Poly K 2,
      f.totalDegree = e → Irreducible (geometric f) →
      CardBound (zeroBox f T) ((e:ℝ)^2) ∨
      ∃ (a : K) (G : Poly (Integers K) 2), a ≠ 0 ∧
        MvPolynomial.map (algebraMap (Integers K) K) G = C a*f ∧ largeCoefficients (C a*f) (B^E) := by
  let terms := jetExponents 2 (e+1)
  let t := terms.card
  obtain ⟨M,hM,reconstruct⟩ := polynomialRelation_or_reconstruction K 2 e t
  obtain ⟨D,hD,power⟩ := constant_times_power_bound M (A*(e*t:ℕ))
  refine ⟨max D A,max_le (hD.trans (le_max_left ..)) (le_max_right ..),?_⟩
  intro B T hB hT cap f df irr
  have nz : f ≠ 0 := fun z ↦ irr.ne_zero (by simp [z,geometric])
  have sub : f.support ⊆ terms := fun _ mem ↦ mem_jetExponents.mpr (Nat.lt_succ_of_le ((le_totalDegree mem).trans_eq df))
  rcases reconstruct T hT f nz df.le ((Nat.sub_le ..).trans (Finset.card_le_card sub)) with
    ⟨H,dH,proper,vanish⟩ | ⟨a,na,size⟩
  · left
    have finite := zeroBox_finite f T hT
    have notDvd : ¬ f ∣ H := fun dv ↦ proper (map_dvd (MvPolynomial.map (algebraMap K (Alg K))) dv)
    have count := affinePlaneIntersection_card f H (irreducible_of_geometric irr) notDvd finite.toFinset
      (fun x hx ↦ ⟨(finite.mem_toFinset.mp hx).2,vanish x (finite.mem_toFinset.mp hx)⟩)
    have card := count.trans (Nat.mul_le_mul_left _ dH)
    rw [df,← pow_two,← Set.ncard_eq_toFinset_card _ finite] at card
    exact ⟨finite,by exact_mod_cast card⟩
  · right
    rw [smul_eq_C_mul] at size
    obtain ⟨G,model⟩ : C a*f ∈ Set.range (MvPolynomial.map (algebraMap (Integers K) K)) := by
      apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
      intro c hc
      obtain ⟨d,hd,rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
      exact ⟨⟨_,(size d hd).1⟩,rfl⟩
    have capSize : M*T^(e*t) ≤ B^(max D A) := calc
      _ ≤ M*(B^A)^(e*t) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hT) cap _) (by linarith)
      _ = M*B^(A*(e*t:ℕ)) := by rw [Real.rpow_mul (by linarith : 0 ≤ B),Real.rpow_natCast]
      _ ≤ B^D := power B hB
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left ..)
    exact ⟨a,G,na,model,fun d hd ↦ ⟨(size d hd).1,fun v ↦ ((size d hd).2 v).trans capSize⟩⟩

end DimensionGrowth
