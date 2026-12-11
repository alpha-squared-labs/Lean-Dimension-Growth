/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarSliceSecondJump
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarExceptionalFrequencies
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarTangentDirectionCut

/-! The exceptional hyperplanes of a quadratic-cubic complete
intersection, and the Fourier estimates of the polar estimates in singular codimension at least five. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

/-- Frequencies with a positive-dimensional projective singular locus
in the hyperplane section, together with zero, have codimension at
least three. The estimate uses only the original two forms. -/
theorem polarFrequency_secondJump_codim {k : Type} [Field k] [IsAlgClosed k]
    [NeZero (2:k)] [NeZero (3:k)] {m : ℕ} {Q F : Poly k m} (width : 5≤m)
    (quad : Q.IsHomogeneous 2) (cubic : F.IsHomogeneous 3) (smooth : singularCone F⊆{0})
    (baseDim : dimAtMost {x | eval x Q=0 ∧ eval x F=0} (m-2:ℕ))
    (isolated : dimAtMost (singularCI ![Q,F]) 1) : codimAtLeast (polarFrequencyJump Q F 1) 3 :=
  polarFrequency_codimThree_of_fixedTangent quad cubic (by omega) baseDim isolated
    (polarPair_fixedTangent_cut width quad cubic smooth isolated)

/-- Both frequency tables, uniform over prime fields of sufficiently
large characteristic, from the singular sum bound of Katz and the
affine point estimate of Marmon. -/
theorem polarSlice_of_katz_marmon {H : EtaleData} (katz : Claim.singularAtInfinity H)
    (marmon : Claim.affineCompleteIntersection) : Claim.polarSlice := by
  apply polarSlice_of_secondJump katz marmon
  intro m hm
  refine ⟨3,?_⟩
  intro k _ _ char Q F quad cubic smooth dimension isolated
  have sizes : m=5 ∨ m=6 := by simpa using hm
  have high : 3<ringChar (Alg k) := char.trans_eq (Algebra.ringChar_eq k (Alg k))
  have nonzero (a : ℕ) (pos : 0<a) (small : a≤3) : (a:Alg k)≠0 := fun eq ↦
    high.not_ge ((Nat.le_of_dvd pos ((ringChar.spec (Alg k) a).mp eq)).trans small)
  let : NeZero (2:Alg k) := ⟨by simpa using nonzero 2 (by decide) (by decide)⟩
  let : NeZero (3:Alg k) := ⟨by simpa using nonzero 3 (by decide) (by decide)⟩
  exact polarFrequency_secondJump_codim (by omega) quad cubic smooth (Or.inr ⟨_,dimension,le_rfl⟩) isolated

end DimensionGrowth
