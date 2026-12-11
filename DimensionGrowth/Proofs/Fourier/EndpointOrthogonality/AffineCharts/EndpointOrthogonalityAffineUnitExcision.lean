/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityAffinePivotCompactification
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityAffinePivotPhase
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointOrthogonalityCurveBaseChange

/-! Fixed action at every precision on each open term of the actual affine
chart localization sequence on a single prescribed proper model. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Stacks.EtaleCohomology
namespace DimensionGrowth.Endpoint
open EndpointOrthogonality EtaleCompactSections EtaleBaseChange EtaleLinearHom ArtinSchreierTwist.FiniteCoefficients
attribute [local instance] chartCoefficientAlgebra
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
variable {k : Type} [Field k] [Fintype k] {n f t : ℕ} (E : Endpoint k n f t) (h l : Vec k n)
    (D : Chart (Alg k) (t+2)) [Nontrivial (chartRing D)] (i : Fin f)
    (C : TauCeti.Compactification (affineChartStructuralMap D f))
local notation "Λ" => Integral k
local notation "slopes" => E.freeCoefficientPolynomial h l
local notation "priorSlopes" => earlierSlopes (slopes) i
local notation "U" => unitChart D (slopes) i
local notation "P" => chartAppendEquations D (priorSlopes)
local notation "u" => affineOpenPivot (P) f ((slopes) i)
local notation "c" => affineClosedPivot D f (priorSlopes)
local notation "O" => C.j ''ᵁ affinePivotOpen D f ((slopes) i)
local notation "T" A:arg => fourierIntegralLevelDiagram (k := k) (MvPolynomial.map (chartMap A) (E.freeVariablePolynomial h l))
local notation "Q" => orderedBoundaryDiagram (((priorSlopes).map (affinePivotOpen D f)).map (fun A ↦ C.j ''ᵁ A)) ((T D) ⋙ extensionByZero C.j (Λ))
local notation "B" => affineUnitCompactification D (slopes) i C

/-- On the induced unit chart, compare with the fixed-action model by proper
base change. Empty charts have zero coefficients directly. -/
theorem affineUnitOpen_fixed (curves : ProperBaseChangeOverAlgClosed.{0,0}) (odd : ringChar k ≠ 2)
    (a d : ℕ) (s : k) : universal k ℤ_[2] s • 𝟙 (moduleCohomology (openLocalization (O).ι ((Q).obj (op a))).X₁ d) = 𝟙 _ := by
  let G := (arithmeticPullback ((u) ≫ (c)) (ModuleCat.{0} (Λ))).obj ((T D).obj (op a))
  let H := fourierCompactModuleFunctor (B).j (Λ) d
  let e := (affineUnitCompactGroups D (slopes) i C (T D) d).app (op a)
  apply fixedScalarUnderIso (L := Λ) e.symm
  rcases subsingleton_or_nontrivial (chartRing (U)) with small | nontriv
  · have empty : IsEmpty (affineFreeChart (U) f) := inferInstanceAs (IsEmpty (PrimeSpectrum (Poly (chartRing (U)) f)))
    have zero : IsZero G := geometricStalks_conservative.isZero_iff.mpr (fun x ↦ (empty.false x).elim)
    exact (H.map_isZero zero).eq_of_src _ _
  · let tU := T (U)
    obtain ⟨V,_,reg⟩ := E.unitChart_absoluteTower_action h l D odd i
    obtain ⟨cmp⟩ := compactModels_of_baseChange V (B) tU (fun z ↦ ⟨2^z.unop,pow_pos (by decide) _,
      fourierIntegralLevelDiagram_annihilator (k := k) _ z.unop⟩) (fun q _ ↦ properBaseChange_of_curves curves q)
      (fun q _ ↦ properBaseChange_of_curves curves q) d
    let level := E.affineUnitStratumLevel h l D i a
    apply fixedScalarUnderIso (L := Λ) ((cmp.app (op a)) ≪≫ (H.mapIso level).symm)
    exact regularPhase_absoluteFixedAtLevel (k := k) _ V reg a d s

end DimensionGrowth.Endpoint
