/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularTernaryCentreTop

/-! The matrix produced by Gauss completion on the `Claim.largeTernaryBlock` chart is
one quarter of the inverse of the original nonsingular symmetric block. -/

public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth.RegularTernaryCentre

/-- The regular ternary centre estimate evaluated on the matrix and homogeneous coefficients of
the completed square. The threshold is uniform in the original form and all endpoint and frequency
parameters. -/
theorem blockRanks (m : ℕ) (regular : Claim.regularTernaryCentre referenceEtale) :
    ∃ p : ℕ, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)], p < ringChar k →
      ∀ (M : Mat k m), M.IsSymm → M.det ≠ 0 → ∀ (B : Fin m → Poly k 3),
      (∀ j, (B j).IsHomogeneous 2) → ∀ (c : Poly k 3), c.IsHomogeneous 3 →
      ∀ (ψ : AddChar k ℂ), ψ ≠ 1 → ∀ (v : Vec (Alg k) m) (σ a d : Alg k), σ ≠ 0 →
      let Z := phase (((4:k)⁻¹ • M⁻¹).map (algebraMap k (Alg k))) (fun j ↦ geometric (B j))
        (geometric c) v σ a d
      (∀ i, codimAtLeast {l | referenceEtale.rank Z ψ l i ≠ 0} (i-3)) ∧
      (Odd m → ∀ l, referenceEtale.rank Z ψ l 6 = 0) := by
  by_cases wide : 7 ≤ m
  · obtain ⟨p,atWidth⟩ := regular m wide
    refine ⟨p,?_⟩
    intro k _ _ _ hp M sym det B bh c ch ψ nt v σ a d nz
    let ι := algebraMap k (Alg k)
    have four : (4:k) ≠ 0 := by
      rw [show (4:k) = 2*2 by norm_num]
      exact mul_ne_zero (NeZero.ne (2:k)) (NeZero.ne (2:k))
    have nd : (((4:k)⁻¹ • M⁻¹).map ι).det ≠ 0 := by
      change (ι.mapMatrix ((4:k)⁻¹ • M⁻¹)).det ≠ 0
      rw [← ι.map_det]
      apply (map_ne_zero ι).mpr
      rw [Matrix.det_smul, Matrix.det_nonsing_inv]
      simpa using mul_ne_zero (pow_ne_zero m (inv_ne_zero four)) (inv_ne_zero det)
    exact atWidth k hp _ _ _ ψ v σ a d nt ((sym.inv.smul _).map ι) nd nz
      (ch.map ι) (fun j ↦ (bh j).map ι)
  · refine ⟨2,?_⟩
    intro k _ _ _ hp M _ _ B _ c _ ψ nt v σ a d nz
    have odd := ne_of_gt hp
    exact ⟨referenceRank_codimension _ _ _ v σ a d nz odd ψ nt,
      referenceRank_oddTop _ _ _ v σ a d nz odd ψ nt⟩

end DimensionGrowth.RegularTernaryCentre
