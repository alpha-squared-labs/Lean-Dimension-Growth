/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightTangentBaseChange
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightTangentComparison

/-! Comparison of the ground tangent pencil of a moving cubic with its
geometric normal form at the same prime. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.MovingEightPair

theorem ground_pencil_geometricFrame {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
    {F : Poly k 8} (hom : F.IsHomogeneous 3) (moving : movingEight (geometric F)) :
    ∃ (P : Pencil k 6), P.hasModel F ∧
      ∃ (Q : Pencil (Alg k) 2) (r : Vec (Alg k) 2 ≃ₗ[Alg k] Vec (Alg k) 2)
        (e d : Vec (Alg k) 6 ≃ₗ[Alg k] Vec (Alg k) 6),
        Q.regular ∧ (∀ t,t≠0 → Q.matrix t≠0) ∧
        ∀ t x,d (geometricMember P t *ᵥ x)=tangentMatrix (r t) (Q.matrix (r t)) *ᵥ e x := by
  let ι := algebraMap k (Alg k)
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero ι).mpr (NeZero.ne (2:k))⟩
  let : NeZero (3:Alg k) := ⟨by simpa only [map_ofNat] using (map_ne_zero ι).mpr (NeZero.ne (3:k))⟩
  obtain ⟨L,N,E,P,split,value,polar,van,_⟩ := ground_tangent_pencil F hom moving
  obtain ⟨J,coords,range⟩ := tangentFrame_baseChange L N E split
  refine ⟨P,⟨E.symm.toLinearMap,E.symm.surjective,fun z ↦ ?_⟩,?_⟩
  · exact (congrArg (fun w ↦ eval w F) (E.apply_symm_apply z)).symm.trans (value (E.symm z).1 (E.symm z).2)
  apply geometric_tangent_comparison (hom.map ι) moving (geometricMap L) (geometricMap N) J coords
  · intro x
    exact van _ (range ▸ (geometricMap L).mem_range_self x)
  · exact fun t ↦ ((P.sym₀.map ι).smul _).add ((P.sym₁.map ι).smul _)
  · exact tangentPolar_baseChange hom L N P polar

end DimensionGrowth.MovingEightPair
