/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneTrace
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence

/-! The four-normal endpoint estimate for every ground-field free
plane. The bound and its support are uniform in the choice of a
geometric basis, complement, mask and residue field. -/

public noncomputable section
open Module
namespace DimensionGrowth

/-- Full ground-field rank of the geometric free directions supplies a
ground-field frame of the precise required pair of sizes. -/
theorem fullRationalEndpointFrame {k : Type} [Field k] {f t : ℕ} (E : Endpoint k (f+t) f t)
    (rank : finrank k (maximalRationalEndpointSpace E) = f) :
    ∃ e : Vec k (f+t) ≃ₗ[k] (Vec k f × Vec k t), rationalEndpointDirections E e := by
  obtain ⟨m,e,dirs,_⟩ := maximalRationalEndpointFrame E
  have total := e.finrank_eq
  simp only [Module.finrank_prod,finrank_fin_fun] at total
  have castFrame {a u : ℕ} (j : Vec k (f+t) ≃ₗ[k] (Vec k a × Vec k u))
      (free : rationalEndpointDirections E j) (ha : a = f) (hu : u = t) :
      ∃ e : Vec k (f+t) ≃ₗ[k] (Vec k f × Vec k t), rationalEndpointDirections E e := by
    subst a
    subst u
    exact ⟨j,free⟩
  exact castFrame e dirs rank (by omega)

/-- The normalized original sum is bounded by C q^(f+1) and is exactly
zero outside the same bounded-complexity geometric support as in the
general claim. Only descent of the free plane is required. -/
theorem fourNormalSingle_fullRationalSpace (f b : ℕ) :
    ∃ (C : ℝ) (b' : ℕ), ∀ (k : Type) [Field k] [Fintype k] (E : Endpoint k (f+4) f 4)
      (ψ : AddChar k ℂ), finrank k (maximalRationalEndpointSpace E) = f → ψ ≠ 1 →
      complexity E.openSet b → (∀ v, dimAtMost (singleEndpointIncidence E v) 2) →
      ∃ S : Set (Vec (Alg k) (f+4)), complexity S b' ∧ codimAtLeast S (f-4) ∧
      ∀ l : Vec k (f+4), ‖E.original ψ 0 l false‖ ≤ C*residueSize k^(f+1) ∧
        (¬ geomGrid S l → E.original ψ 0 l false = 0) := by
  classical
  obtain ⟨A,complex⟩ := singleEndpointIncidence_complexity (f+4) f 4 b
  obtain ⟨C,count⟩ := finiteFieldConstructible_count ((4+1)+A) (4+1)
  obtain ⟨B,support⟩ := singleEndpoint_supportGeometry f 4
  refine ⟨C,B,?_⟩
  intro k _ _ E ψ rank hψ mask dim
  obtain ⟨e,dirs⟩ := fullRationalEndpointFrame E rank
  obtain ⟨S,hS,cod,keep⟩ := support k E
  refine ⟨S,hS,cod,?_⟩
  intro l
  let ι := algebraMap k (Alg k)
  let V := normalCovector E.frame (extendVec ι l)
  let X := singleEndpointIncidence E V
  obtain ⟨J,g,formula⟩ := rationalEndpointPlane_orthogonality E e dirs ψ hψ l
  let Y := J ⁻¹' X
  let Z := {z : Vec k (4+1) | geomGrid Y z}
  have cx : complexity Y ((4+1)+A) := complexity_linearPullback J.toLinearMap (complex k E mask V)
  have dx : dimAtMost Y 2 := dimAtMost_of_affineDim_le _ ((linearImage_dimension_le X Y
    J.toLinearMap J.symm.toLinearMap (fun _ hx ↦ hx) (fun z _ ↦ J.symm_apply_apply z)).trans
    (affineDim_le_of_dimAtMost (d := 2) (dim V)))
  have card : (Z.ncard:ℝ) ≤ C*residueSize k^2 := (count k Y 2 cx dx).2
  have amp := (endpointPhaseSum_le_card ψ Z g).trans card
  have q : 0 < residueSize k := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · rw [formula,norm_mul,norm_div,norm_pow,Complex.norm_natCast]
    change (residueSize k^f/residueSize k) * ‖phaseSum ψ Z g‖ ≤ _
    apply (mul_le_mul_of_nonneg_left amp (div_nonneg (pow_nonneg q.le _) q.le)).trans
    exact le_of_eq (by field_simp; ring)
  · intro outside
    have empty : Z = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun z hz ↦ outside (keep _ ⟨J (extendVec ι z),hz⟩))
    rw [formula]
    change _ * phaseSum ψ Z g = 0
    simp [empty,phaseSum]

end DimensionGrowth
