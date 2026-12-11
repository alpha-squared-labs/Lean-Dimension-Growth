/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.DeterminantCharts.RatioDeterminantGraphLocalization
public import DimensionGrowth.Proofs.Fourier.CubicRatio.DeterminantCharts.RatioDeterminantPhaseBound
public import DimensionGrowth.Proofs.Fourier.CubicRatio.Descent.RatioManuscriptKummerCompact
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularPencils.RegularTernaryCentreGraphCompact
import TauCeti.RingTheory.FiniteType.PointSeparation

/-! Compact cohomology of the determinant-open ratio pencil in the six-variable regular-pencil count
on the original signed graph and on the Cartesian two-variable chart. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.RatioLeray
open RatioChart RegularTernaryCentre BettiPhaseGraph ConstructiblePhaseModel
  EtaleCompactSections EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients FourierConstructibleCurve KummerSign
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 150000
attribute [local irreducible] pencilPolynomial pencilNumerator pencilPhase

variable {k : Type} [Field k] [Fintype k] (P : Pencil (Alg k) 6) (ν : Vec (Alg k) 6)
    (l : Vec (Alg k) 2) (U κ : Alg k) (nz : U ≠ 0) (c : Bool)
local notation "Ω" => Alg k
local notation "S₀" => ratioTorusSource U c
local notation "d₁" => MvPolynomial.map (algebraMap (Alg k) (S₀)) (pencilPolynomial P).det
local notation "B₁" => Localization.Away (d₁)
local notation "j₁" => algebraMap (Poly (S₀) 2) (B₁)
local notation "orig" => ratioPullback (dilation (determinantPencilFibre (k:=k) P ν l)) U κ c
local notation "H" => graph ((orig).domain 0) ((orig).value 0) ((orig).unit 0)
local notation "phase₁" => chartFraction (d₁) (C (lambda U c : S₀) * MvPolynomial.map (algebraMap (Alg k) (S₀)) (pencilNumerator P ν l)) +
  (j₁) (C (algebraMap (Alg k) (S₀) (-κ) * rho U c))
local notation "unit₁" => (j₁) (d₁)
local notation "gnd" => ((algebraMap Ω (B₁)).comp (algebraMap k Ω)).toAlgebra

include nz in
/-- On a nonempty determinant chart the same compactification computes the
public rank in every degree for the original additive phase and Kummer unit. -/
theorem determinantRatio_compactRanks
    [Nontrivial (Localization.Away (MvPolynomial.map (algebraMap (Alg k) (ratioTorusSource U c)) (pencilPolynomial P).det))]
    (odd : ringChar k ≠ 2) (ψ : AddChar k ℂ) :
    letI := gnd
    ∃ (J : TauCeti.Compactification (Spec.algebraMap Ω (B₁))) (et : Algebra.Etale (B₁) (Cover (unit₁))), ∀ i,
      referenceEtale.rank (orig) ψ 0 i =
        compactTowerRank J.j (signedTower (k:=k) (phase₁) (unit₁) et) geometricCoefficientEmbedding ψ i := by
  let := gnd
  have := @IsScalarTower.of_algebraMap_eq k Ω (B₁) _ _ _ _ _ (gnd) (fun _ ↦ rfl)
  have two := (Deligne.geometricTwo_neZero odd).out
  obtain ⟨e,coord⟩ := determinantGraph_localization P ν l U κ nz c two
  let A := Poly Ω 6 ⧸ vanishingIdeal Ω (H)
  let g := determinantGraphMask Ω
  let L := Localization.Away (Ideal.Quotient.mk (vanishingIdeal Ω (H)) g)
  have : Algebra.FiniteType Ω L := Algebra.FiniteType.trans (S:=A) inferInstance inferInstance
  have : Algebra.FiniteType Ω (B₁) := Algebra.FiniteType.equiv inferInstance e
  obtain ⟨f,_⟩ := TauCeti.exists_algHom_apply_ne_zero_of_not_isNilpotent (k:=Ω) (K:=Ω) (x:=(1:B₁)) not_isNilpotent_one
  have non : (H).Nonempty := (determinantGraph_points P ν l U κ nz c) ▸ ⟨_,⟨f,rfl⟩⟩
  obtain ⟨b,size⟩ := determinantRatio_bounded P ν l U κ c
  have cx : ∃ d, complexity (H) d := ⟨_,complexity_nullary (orig) size⟩
  let M := polynomialConstructibleModel (k:=k) (H) (coordinate (n:=4) 0) cx non
  let V := polynomialConstructibleModel (k:=k) (H) (coordinate (n:=4) 1) cx non
  have two' : IsUnit (2:B₁) := by simpa only [map_ofNat] using two.isUnit.map (algebraMap Ω (B₁))
  let et := chartKummerEtale (unit₁) (IsLocalization.Away.algebraMap_isUnit (d₁)) two'
  have phase : e (algebraMap A L M.phase) = (phase₁) :=
    (coord (coordinate (k:=k) (n:=4) 0)).trans (aeval_X ..)
  have unit : e (algebraMap A L V.phase) = (unit₁) :=
    (coord (coordinate (k:=k) (n:=4) 1)).trans (aeval_X ..)
  let ι := geometricCoefficientEmbedding
  obtain ⟨J,ranks⟩ := signedOnAffineChart M V g (determinantGraph_principal P ν l U κ nz c two)
    (unit_nonzero (orig) size) odd ι ψ e (phase₁) (unit₁) et phase unit
  refine ⟨J,et,fun i ↦ ?_⟩
  exact (Fourier.boundedPhase_graphRank (orig) size odd referenceEtaleGraphSeed ι ψ 0 i).trans
    ((Fourier.weightedPolynomialSignedIso (H) _ _ cx (unit_nonzero (orig) size) non odd ι ψ i).toLinearEquiv.finrank_eq.trans (ranks i))

/-- If the determinant polynomial vanishes identically, both ratio charts
have empty spatial support and every public compact rank is zero. -/
theorem determinantRatio_emptyRanks (zero : (pencilPolynomial P).det = 0) (ψ : AddChar k ℂ) (i : ℕ) :
    referenceEtale.rank (orig) ψ 0 i = 0 := by
  have empty : (orig).domain 0 = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have non : eval (front (n:=2) x) (pencilPolynomial P).det ≠ 0 := hx.2.2
    exact non (by rw [zero,map_zero])
  have small : affineDim ((orig).domain 0) ≤ 1 := by
    rw [empty,affineDim,vanishingIdeal_empty,ringKrullDim_eq_bot_of_subsingleton]
    exact bot_le
  exact (geometricRanks_low _ geometricCoefficientEmbedding (orig) ψ 0 i small).trans
    (geometricOpenRanks_empty _ geometricCoefficientEmbedding (orig) ψ 0 i empty)

end DimensionGrowth.RatioLeray
