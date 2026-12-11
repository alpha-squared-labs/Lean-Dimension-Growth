/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioRationalLerayRows
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierSectionUniversalCoefficients
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierSelectedOrderTorsion

/-! Compact Leray on the selected integral character of the original
signed tower. Its relative hypotheses involve only this character. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.RatioLeray
open EndpointOrthogonality BettiPhaseGraph EtaleCompactSections EtaleLinearHom DimensionGrowth.Fourier
  KummerSign EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k K A : Type} [Field k] [Fintype k] [Field K] [IsAlgClosed K] [NeZero (2:K)]
    [CommRing A] [Nontrivial A] [Algebra k A] (r v : A) (et : Algebra.Etale A (Cover v))
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    {Y : Scheme.{0}} (f : Spec (.of A) ⟶ Y) (g : Y ⟶ Spec (.of K))
    (J : TauCeti.Compactification f) (D : TauCeti.Compactification g) (B : TauCeti.Compactification (f ≫ g))
local notation "O" => ↥(characterOrder ι ψ)
local notation "π" => (characterOrderMap ι ψ).toRingHom
local notation "sign" => (extendCoeff (Spec (.of A)) (π)).obj (signSheaf v et (Integral k))
local notation "T" => orderTraceDiagram ι ψ k r ⋙ tensorCoefficientRight (sign)
local notation "rows" q:arg => (T) ⋙ chartCompactHigherImage J (O) q
local notation "Q" C:arg => (binaryDenominators C).Q

/-- The character-specialized absolute rank vanishes above the critical row
plus one when its compact degree two and the higher relative rows vanish
after inverting two on the diagrams over that character's own order. -/
theorem signedCompactRank_zero_of_curveRows (odd : ringChar k ≠ 2) (dim : topologicalKrullDim D.Xbar ≤ 1)
    (u : ℕ) (higher : ∀ q > u, IsZero ((Q (ℕᵒᵖ ⥤ ModSheaf Y (O))).obj (rows q)))
    (top : IsZero ((Q (ℕᵒᵖ ⥤ ModuleCat.{0} (O))).obj ((rows u) ⋙ fourierCompactModuleFunctor D.j (O) 2)))
    (d : ℕ) (above : u+2 ≤ d) :
    compactTowerRank B.j (signedTower (k:=k) r v et) ι ψ d = 0 := by
  have tors (a : ℕᵒᵖ) : ∃ n : ℕ, (2^n : ℕ) • 𝟙 ((T).obj a) = 0 :=
    ⟨a.unop,coefficientAnnihilator_map (tensorCoefficientRight (sign)) (orderTraceDiagram_exponent ι ψ k r a.unop)⟩
  have z := curveTop_of_rationalRows f g J D B (T) dim tors u higher top (orderToCharacterField ι ψ) d above
  rw [compactTowerRank_of_orderSystem ι ψ B.j d _ (T) (signedPrecision_smallOrderIso ι ψ r v et odd) odd]
  let H := (ModuleCat.extendScalars (orderToCharacterField ι ψ)).obj (limit ((T) ⋙ fourierCompactModuleFunctor B.j (O) d))
  have : Subsingleton H := ModuleCat.isZero_iff_subsingleton.mp z
  exact Module.finrank_zero_of_subsingleton

end DimensionGrowth.RatioLeray
