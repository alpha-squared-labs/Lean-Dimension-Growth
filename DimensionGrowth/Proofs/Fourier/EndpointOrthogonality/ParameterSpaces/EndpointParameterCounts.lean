/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointIncidenceFamily
import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarProjection
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.LargeFibres
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates

/-! Counts on the original finite-field parameter grid for the two-dimensional and
three-dimensional endpoint fibres in the count for four normal variables with finite projective
base. -/

@[expose] public noncomputable section
namespace DimensionGrowth

variable {k : Type} [Field k] {t f : ℕ}

def twoEndpointStratum (M : NormalForms k t f) (d : ℕ) : Set (Vec k (t+f)) :=
  {z | let S := twoEndpointFiber M (front z) (back z)
       S.Nonempty ∧ affineDim S = d}

private theorem endpointFamily_fibre (M : NormalForms k t f) (z : Vec k (t+f)) :
    {x | Fin.append z x ∈ twoEndpointFamily M} = twoEndpointFiber M (front z) (back z) := by
  ext x
  simp [twoEndpointFamily,joint]

theorem fullEndpointFamily_fibre (M : NormalForms k t f) (z : Vec k (t+f)) :
    {x | Fin.append z x ∈ fullEndpointFamily M} = fullEndpointFiber M (front z) (back z) := by
  ext x
  simp [fullEndpointFamily,joint]

/-- Uniform complexity in the displacement and frequency of the exact
nonempty strata, prior to choosing the field and its quadratic system. -/
theorem twoEndpointStratum_complexity (t f d : ℕ) :
    ∃ b, ∀ (k : Type) [Field k] [IsAlgClosed k] (M : NormalForms k t f), complexity (twoEndpointStratum M d) b := by
  obtain ⟨a,fam⟩ := twoEndpointFamily_complexity t f
  obtain ⟨b,strata⟩ := fibreDimensionStratum_complexity (t+f) (t+2) a d
  refine ⟨b,fun k _ _ M ↦ ?_⟩
  simpa only [twoEndpointStratum,endpointFamily_fibre] using strata k _ (fam k M)

/-- All fibres of dimension at least two occupy dimension at most eight
in the original (p,v) space for four normal variables. -/
theorem quaternaryFullEndpoints_largeFibres_dimension [IsAlgClosed k] (M : NormalForms k 4 f) :
    dimAtMost {z : Vec k (4+f) | 2 ≤ affineDim (fullEndpointFiber M (front z) (back z))} 8 := by
  have fam := fullEndpointFamily_complexity M
  obtain ⟨_,cover⟩ := largeFibreCover (4+f) (4+2) ((4+f)+(4+2)+(f+5)+1) 8 1
  obtain ⟨S,_,dim,sub⟩ := cover k _ fam (fullEndpointFamily_dimension M)
  apply dimAtMost_subset _ dim
  intro z hz
  apply sub
  change ¬dimAtMost {x | Fin.append z x ∈ fullEndpointFamily M} (1:ℕ)
  rw [fullEndpointFamily_fibre]
  intro low
  exact (by decide : ¬(2 : WithBot ℕ∞) ≤ 1) (hz.trans (affineDim_le_of_dimAtMost low))

theorem quaternaryEndpoints_largeFibres_dimension [IsAlgClosed k] (M : NormalForms k 4 f) :
    dimAtMost {z : Vec k (4+f) | 2 ≤ affineDim (twoEndpointFiber M (front z) (back z))} 8 := by
  apply dimAtMost_subset _ (quaternaryFullEndpoints_largeFibres_dimension M)
  intro z hz
  exact hz.trans (affineDim_mono (show twoEndpointFiber M (front z) (back z) ⊆
    fullEndpointFiber M (front z) (back z) from fun _ h ↦ ⟨h.1,h.2.2.2⟩))

/-- The original rational parameter counts are O_f(q^8) at dimension two
and O_f(q^5) at dimension three. Only the latter uses generic finiteness
and the bound on nonzero output levels. Coefficients may be geometric. -/
theorem quaternaryEndpointParameter_counts (f : ℕ) :
    ∃ C : ℝ, ∀ (k : Type) [Field k] [Fintype k] (M : NormalForms (Alg k) 4 f),
      CardBound {z : Vec k (4+f) | geomGrid (twoEndpointStratum M 2) z} (C * residueSize k ^ 8) ∧
      (M.genericallyFinite → (∀ y ≠ 0, affineDim (M.fiber y) ≤ 1) →
        CardBound {z : Vec k (4+f) | geomGrid (twoEndpointStratum M 3) z} (C * residueSize k ^ 5)) := by
  obtain ⟨b₂,c₂⟩ := twoEndpointStratum_complexity 4 f 2
  obtain ⟨b₃,c₃⟩ := twoEndpointStratum_complexity 4 f 3
  obtain ⟨C₂,count₂⟩ := finiteFieldConstructible_count b₂ (4+f)
  obtain ⟨C₃,count₃⟩ := finiteFieldConstructible_count b₃ (4+f)
  refine ⟨max C₂ C₃,?_⟩
  intro k _ _ M
  have dim₂ : dimAtMost (twoEndpointStratum M 2) (8:ℕ) := dimAtMost_subset
    (fun z hz ↦ (show affineDim (twoEndpointFiber M (front z) (back z)) = 2 from hz.2).ge)
    (quaternaryEndpoints_largeFibres_dimension M)
  have qpos : 0 ≤ residueSize k := by unfold residueSize; positivity
  refine ⟨(count₂ k _ 8 (c₂ _ M) dim₂).weaken (mul_le_mul_of_nonneg_right
    (le_max_left ..) (pow_nonneg qpos _)),?_⟩
  intro gen fib
  have cod := quaternaryEndpoints_threeDimensional_codim M gen fib
  have dim₃ : dimAtMost (twoEndpointStratum M 3) (5:ℕ) := by
    apply dimAtMost_subset (S := twoEndpointStratum M 3)
      (T := {z : Vec (Alg k) (4+f) | affineDim (twoEndpointFiber M (front z) (back z)) = 3})
      (fun _ h ↦ h.2)
    obtain empty | ⟨_,le⟩ := cod
    · exact Or.inl empty
    · apply dimAtMost_of_affineDim_le
      exact le.trans (by exact_mod_cast (show 4+f-(f-1) ≤ 5 by omega))
  exact (count₃ k _ 5 (c₃ _ M) dim₃).weaken
    (mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg qpos _))

end DimensionGrowth
