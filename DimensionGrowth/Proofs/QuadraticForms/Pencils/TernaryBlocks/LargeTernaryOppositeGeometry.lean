/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernaryNonzeroTailPolar
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernaryZeroTailPolar
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightOppositeRows
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricShiftHyperplanes
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.AmbientMarkedProjection
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus

/-! Displacement and endpoint deletion estimates for the opposite scalar
in the count for a large ternary quadratic block. The binary differential controls nonzero tails, and the
kernel of the binary output map controls the tangential subspace. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)] [NeZero (3:k)] {m : ℕ}

/-- In the effective `Claim.largeTernaryBlock` coordinates, ranks at most two cost five
displacement conditions and ranks three or four cost one. Every
hyperplane on which the translate agrees identically costs five. -/
theorem largeTernary_oppositeGeometry_of_six (hm : 6≤m) {F : Poly k (m+3)} (hom : F.IsHomogeneous 3)
    (M : Mat k m) (sym : M.IsSymm) (det : M.det≠0)
    (B : Fin m → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2) (C : Poly k 3) (ch : C.IsHomogeneous 3)
    (rk : 2≤finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))))
    (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun z ↦ eval z C) x t) :
    (∀ r, codimAtLeast {h | (hessian F h).rank=r} (MovingEightOpposite.shiftCost r)) ∧
    (∀ J : Submodule k (Vec k (m+3)), finrank k J+1=m+3 →
      codimAtLeast {h | ∀ x∈J,eval (x+h) F=eval x F} 5) := by
  let R := splitEndpointCoordinates k m 3
  let T := {d : Vec k m | (hessian F (Fin.append d (0:Vec k 3))).rank≤2}
  let I := R.symm.toLinearMap.comp (LinearMap.inl k (Vec k m) (Vec k 3))
  have tangential := largeTernary_zeroTail_dimension hom M sym det B bh C ch rk model
  have transverse := largeTernary_nonzeroTail_dimension (by omega) hom M sym det B bh C ch rk model
  have low : dimAtMost {h | (hessian F h).rank≤2} (m-2:ℕ) := by
    have tang : dimAtMost (I '' T) (m-2:ℕ) := dimAtMost_of_affineDim_le _
      ((linearImage_affineDim_le I T).trans (affineDim_le_of_dimAtMost tangential))
    have two : (2:ℕ) ≤ m-2 := by omega
    have rest := dimAtMost_of_affineDim_le _ ((affineDim_le_of_dimAtMost transverse).trans
      (show (2:WithBot ℕ∞) ≤ ↑(m-2) by exact_mod_cast two))
    apply dimAtMost_subset _ (dimAtMost_union tang rest)
    intro h hh
    by_cases z : (R h).2=0
    · have rebuild : I (R h).1=h := by
        change R.symm ((R h).1,0)=h
        rw [←z,R.symm_apply_apply]
      exact Or.inl ⟨(R h).1,show (hessian F (I (R h).1)).rank≤2 from rebuild.symm ▸ hh,rebuild⟩
    · exact Or.inr ⟨z,hh⟩
  have all (z) : eval z F = quadricZeroCentreModel M B (fun t ↦ eval t C) (R z).1 (R z).2 :=
    (congrArg (fun v ↦ eval v F) (R.symm_apply_apply z)).symm.trans (model _ _)
  let j := Fin.natAdd m (0:Fin 3)
  have medium : dimAtMost {h | (hessian F h).rank≤4} (m+2:ℕ) := by
    apply dimAtMost_subset (T:={h | eval h (X j : Poly k (m+3))=0}) _ (hypersurface_dimAtMost (X_ne_zero j))
    intro h hh
    rw [Set.mem_ofPred_eq,eval_X]
    by_contra nz
    have big := (largeTernary_displacementRanks hom R.toLinearMap R.surjective M sym det B bh C ch all h).1 nz
    exact (by omega : ¬m≤4) (big.trans hh)
  constructor
  · intro r
    unfold MovingEightOpposite.shiftCost
    split_ifs with two four
    · refine Or.inr ⟨by omega,?_⟩
      rw [show m+3-5=m-2 by omega]
      exact (affineDim_mono (S:={h | (hessian F h).rank=r}) (T:={h | (hessian F h).rank≤2})
        (fun h hr ↦ (show (hessian F h).rank=r from hr).le.trans two)).trans (affineDim_le_of_dimAtMost low)
    · refine Or.inr ⟨by omega,?_⟩
      rw [show m+3-1=m+2 by omega]
      exact (affineDim_mono (S:={h | (hessian F h).rank=r}) (T:={h | (hessian F h).rank≤4})
        (fun h hr ↦ (show (hessian F h).rank=r from hr).le.trans four)).trans (affineDim_le_of_dimAtMost medium)
    · exact Or.inr ⟨Nat.zero_le _,(affineDim_mono (Set.subset_univ _)).trans_eq (by simp [affineDim_univ])⟩
  · intro J dim
    refine Or.inr ⟨by omega,?_⟩
    rw [show m+3-5=m-2 by omega]
    exact (affineDim_mono fun h hz ↦ cubicHyperplaneTranslation_rank hom J dim h hz).trans
      (affineDim_le_of_dimAtMost low)

/-- Displacement geometry at the widths of the count for a large ternary quadratic block. -/
theorem largeTernary_oppositeGeometry (hm : 7≤m) {F : Poly k (m+3)} (hom : F.IsHomogeneous 3)
    (M : Mat k m) (sym : M.IsSymm) (det : M.det≠0)
    (B : Fin m → Poly k 3) (bh : ∀ i,(B i).IsHomogeneous 2) (C : Poly k 3) (ch : C.IsHomogeneous 3)
    (rk : 2≤finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))))
    (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun z ↦ eval z C) x t) :
    (∀ r, codimAtLeast {h | (hessian F h).rank=r} (MovingEightOpposite.shiftCost r)) ∧
    (∀ J : Submodule k (Vec k (m+3)), finrank k J+1=m+3 →
      codimAtLeast {h | ∀ x∈J,eval (x+h) F=eval x F} 5) :=
  largeTernary_oppositeGeometry_of_six (by omega) hom M sym det B bh C ch rk model

end DimensionGrowth
