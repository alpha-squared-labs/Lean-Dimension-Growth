/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityRegularTowerDoubleLift
public import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.GeometricConstructiblePhaseRank

/-! Actual transition maps of the constructible cut used by the geometric
rank realization, including the boundary of its marked interior. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.ConstructiblePhaseModel
open EndpointOrthogonality EtaleCompactSections EtaleLinearHom FourierConstructibleCurve ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n : ℕ} {S : Set (Vec (Alg k) n)} {v : Vec (Alg k) n → Alg k}
    (M : ConstructiblePhaseModel (k := k) S v)
local notation "A" => fourierComponentRing S
local notation "X" => Spec (.of (A))
local notation "Λ" => Integral k
local notation "Φ" x:arg => geometricStalks (X) (Λ) x
variable [Nontrivial (fourierComponentRing S)] [Algebra k (fourierComponentRing S)]
local notation "T" => fourierIntegralLevelDiagram (k := k) M.phase
local notation "F" => (T) ⋙ M.cut

private def cutRegularStalk (x : (X)) (inside : x ∈ M.locus) (a : ℕ) :
    (Φ x).obj ((F).obj (op a)) ≅ regularLevelModule k a :=
  ((M.cut_stalks ((T).obj (op a)) _ (geometricPoint x)).1 (by simpa only [geometricPoint_image] using inside)).some ≪≫
    regularResidualStalk (k := k) M.phase x a

/-- The actual successor map of the chosen constructible cut is an
epimorphism, including at points of the cut outside its interior. -/
theorem cut_regularReduction_epi (a : ℕ) : Epi ((F).map (homOfLE a.le_succ).op) := by
  apply (geometricStalks_conservative.jointlyReflectEpimorphisms.epi_iff _).mpr
  intro x
  have : (Φ x).Additive := (Φ x).additive_of_preserves_binary_products
  by_cases mem : x ∈ M.locus
  · exact regularReduction_epi_of_doubleLift ((T).map (homOfLE a.le_succ).op) (M.cut ⋙ (Φ x)) a
      (phaseLevel_doubleLift M.phase a) (cutRegularStalk M x mem (a+1)) (cutRegularStalk M x mem a)
  · have z := (M.cut_stalks ((T).obj (op a)) _ (geometricPoint x)).2
        (show geometricPoint x default ∉ M.locus by simpa only [geometricPoint_image] using mem)
    exact ⟨fun g h _ ↦ z.eq_of_src g h⟩

/-- Over every point retained by the constructible cut, the whole
integral stalk diagram of the chosen cut is the regular coefficient tower. -/
@[no_expose] def cut_regularStalkTower (x : (X)) (inside : x ∈ M.locus) :
    regularCoefficientDiagram k ≅ (F) ⋙ (Φ x) := by
  apply regularTowerIso
  · intro a
    have := M.cut_regularReduction_epi a
    exact inferInstanceAs (Epi ((Φ x).map ((F).map (homOfLE a.le_succ).op)))
  · exact fun a ↦ ⟨(cutRegularStalk M x inside a).symm⟩

/-- Outside the chosen constructible locus every level and the entire
stalk diagram vanish. -/
theorem cut_stalkTower_isZero (x : (X)) (outside : x ∉ M.locus) :
    IsZero ((F) ⋙ (Φ x)) := by
  apply ((F) ⋙ (Φ x)).isZero_iff.mpr
  intro a
  exact (M.cut_stalks ((T).obj a) _ (geometricPoint x)).2 (by simpa only [geometricPoint_image] using outside)

end DimensionGrowth.ConstructiblePhaseModel
