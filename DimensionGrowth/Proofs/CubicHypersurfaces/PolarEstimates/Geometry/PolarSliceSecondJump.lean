/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarSliceFrequencyRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarFrequencyFirstJump
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarFrequencySectionDimension
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarSectionContact

/-! The second frequency jump of a quadratic-cubic intersection in five
or six variables is the remaining contact estimate for the two finite
field Fourier tables in `Claim.polarSlice`. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth

/-- The normals for which the singular cone of a hyperplane section
has dimension at least two, together with the zero normal, have
codimension at least three. -/
def PolarSliceSecondJump : Prop :=
  ∀ m ∈ [5,6], ∃ p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k], p₀<ringChar k →
    ∀ Q F : Poly (Alg k) m, Q.IsHomogeneous 2 → F.IsHomogeneous 3 → singularCone F⊆{0} →
      affineDim {x | eval x Q=0 ∧ eval x F=0} = ↑(m-2) → dimAtMost (singularCI ![Q,F]) 1 →
      codimAtLeast (polarFrequencyJump Q F 1) 3

theorem polarSlice_frequencyGeometry_of_secondJump (second : PolarSliceSecondJump) :
    PolarSliceFrequencyGeometry := by
  intro m hm
  obtain ⟨p,test⟩ := second m hm
  refine ⟨max p 3,?_⟩
  intro k _ _ char Q F quad cubic smooth dim isolated
  have sizes : m=5 ∨ m=6 := by simpa using hm
  have width : 5≤m := by omega
  have high : 3<ringChar (Alg k) :=
    ((le_max_right p 3).trans_lt char).trans_eq (Algebra.ringChar_eq k (Alg k))
  let : NeZero (3:Alg k) := ⟨fun z ↦ high.not_ge (Nat.le_of_dvd (by decide : 0<3)
    ((ringChar.spec (Alg k) 3).mp (by simpa using z)))⟩
  refine ⟨polarFrequency_firstJump_codim (by omega) quad cubic (Or.inr ⟨_,dim,le_rfl⟩) isolated,
    test k ((le_max_left p 3).trans_lt char) Q F quad cubic smooth dim isolated,?_⟩
  intro v nv
  refine ⟨polarPair_frequencySectionDimension width quad cubic smooth isolated v nv,
    polarSection_arbitraryContact_dimension quad cubic v nv (d:=1) isolated,?_⟩
  intro pairSmooth
  exact polarSection_arbitraryContact_dimension quad cubic v nv (d:=0)
    (dimAtMost_zero_of_finite ((Set.finite_singleton _).subset pairSmooth))

/-- The Katz and Marmon inequalities and the second-jump codimension
give both Fourier tables for every original additive character. -/
theorem polarSlice_of_secondJump {H : EtaleData} (katz : Claim.singularAtInfinity H)
    (marmon : Claim.affineCompleteIntersection) (second : PolarSliceSecondJump) : Claim.polarSlice :=
  polarSlice_of_frequencyGeometry katz marmon (polarSlice_frequencyGeometry_of_secondJump second)

end DimensionGrowth
