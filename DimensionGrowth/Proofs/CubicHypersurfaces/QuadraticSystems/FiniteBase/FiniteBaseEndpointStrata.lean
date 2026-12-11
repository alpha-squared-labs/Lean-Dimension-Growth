/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointParameterCounts
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarProjection
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates

/-! The count for four normal variables with finite projective base with the full residue set at
both endpoints. The two vanishing endpoints have their own exceptional displacement and frequency,
which are needed when the injective twist map is unavailable. -/

@[expose] public noncomputable section
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] {f : ℕ}

def fullEndpointStratum (M : NormalForms k 4 f) (d : ℕ) : Set (Vec k (4+f)) :=
  {z | let S := fullEndpointFiber M (front z) (back z)
       S.Nonempty ∧ affineDim S = d}

theorem fullEndpointStratum_complexity (f d : ℕ) :
    ∃ b, ∀ (k : Type) [Field k] [IsAlgClosed k] (M : NormalForms k 4 f), complexity (fullEndpointStratum M d) b := by
  obtain ⟨b,strata⟩ := fibreDimensionStratum_complexity (4+f) 6 ((4+f)+6+(f+5)+1) d
  refine ⟨b,?_⟩
  intro k _ _ M
  simpa only [fullEndpointStratum,fullEndpointFamily_fibre] using strata k _ (fullEndpointFamily_complexity M)

omit [IsAlgClosed k] in
private theorem dimension_two_of_not_three {n : ℕ} {S : Set (Vec k n)} (cap : dimAtMost S 3)
    (ne : affineDim S ≠ 3) : dimAtMost S 2 := by
  obtain empty | ⟨r,hd,le⟩ := cap
  · exact Or.inl empty
  · have h : r ≠ 3 := fun eq ↦ ne (by simp only [hd,eq,Nat.cast_ofNat])
    exact Or.inr ⟨r,hd,by omega⟩

/-- All the nonopposite scalar solutions have dimension at most three.
A three-dimensional part either retains two nonzero outputs or has both
outputs zero. -/
theorem finiteBase_fullEndpoint_dimension (M : NormalForms k 4 f) (finite : M.base.Finite)
    (p : Vec k 4) (v : Vec k f) :
    dimAtMost (fullEndpointFiber M p v) 3 ∧
    (affineDim (fullEndpointFiber M p v) = 3 →
      affineDim (twoEndpointFiber M p v) = 3 ∨ affineDim (twoZeroEndpointsFiber M p v) = 3) := by
  have cap := quaternaryEndpoints_finiteBase M finite p v
  have small := finiteBase_oneZeroEndpoint M finite p v
  have both := (finiteBase_twoZeroEndpoints M finite).1 p v
  rw [fullEndpointFiber_partition]
  refine ⟨dimAtMost_union (dimAtMost_union cap (dimAtMost_of_affineDim_le _
    ((affineDim_le_of_dimAtMost small).trans (by decide : (2:WithBot ℕ∞) ≤ 3)))) both,?_⟩
  intro hd
  by_contra! neither
  have le := affineDim_le_of_dimAtMost (dimAtMost_union (dimAtMost_union
    (dimension_two_of_not_three cap neither.1) small) (dimension_two_of_not_three both neither.2))
  rw [hd] at le
  norm_num at le

/-- Uniform estimates in the original residue parameters, with all
endpoint values included. At the two-zero endpoints alone the dimension
three stratum costs f+3 conditions, as encoded in finiteBase_twoZeroEndpoints. -/
theorem finiteBase_fullEndpoint_counts (f : ℕ) :
    ∃ C : ℝ, ∀ (k : Type) [Field k] [Fintype k] (M : NormalForms (Alg k) 4 f),
      CardBound {z : Vec k (4+f) | geomGrid (fullEndpointStratum M 2) z} (C * residueSize k ^ 8) ∧
      (M.base.Finite → M.genericallyFinite →
        CardBound {z : Vec k (4+f) | geomGrid (fullEndpointStratum M 3) z} (C * residueSize k ^ 5)) := by
  obtain ⟨b₂,c₂⟩ := fullEndpointStratum_complexity f 2
  obtain ⟨b₃,c₃⟩ := fullEndpointStratum_complexity f 3
  obtain ⟨C₂,count₂⟩ := finiteFieldConstructible_count b₂ (4+f)
  obtain ⟨C₃,count₃⟩ := finiteFieldConstructible_count b₃ (4+f)
  refine ⟨max C₂ C₃,?_⟩
  intro k _ _ M
  have dim₂ : dimAtMost (fullEndpointStratum M 2) (8:ℕ) := dimAtMost_subset
    (fun z hz ↦ (show affineDim (fullEndpointFiber M (front z) (back z)) = 2 from hz.2).ge)
    (quaternaryFullEndpoints_largeFibres_dimension M)
  have qpos : 0 ≤ residueSize k := by unfold residueSize; positivity
  refine ⟨(count₂ k _ 8 (c₂ _ M) dim₂).weaken
    (mul_le_mul_of_nonneg_right (le_max_left ..) (pow_nonneg qpos _)),?_⟩
  intro finite gen
  have small {j : ℕ} {S : Set (Vec (Alg k) (4+f))} (cod : codimAtLeast S j)
      (cap : 4+f-j ≤ 5) : dimAtMost S (5:ℕ) := by
    obtain empty | ⟨_,le⟩ := cod
    · exact Or.inl empty
    · exact dimAtMost_of_affineDim_le _ (le.trans (by exact_mod_cast cap))
  have two := small (quaternaryEndpoints_threeDimensional_codim M gen
    (fun y _ ↦ affineDim_le_of_dimAtMost (normalForms_finiteBase_fibers M finite y))) (by omega)
  have zero := small (finiteBase_twoZeroEndpoints M finite).2 (by omega)
  have dim₃ : dimAtMost (fullEndpointStratum M 3) (5:ℕ) := by
    apply dimAtMost_subset _ (dimAtMost_union two zero)
    exact fun z hz ↦ (finiteBase_fullEndpoint_dimension M finite (front z) (back z)).2 hz.2
  exact (count₃ k _ 5 (c₃ _ M) dim₃).weaken
    (mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg qpos _))

end DimensionGrowth
