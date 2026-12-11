/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.Descent.RatioSpatialHigherRows
public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioCharacterOrderLeray
public import DimensionGrowth.Proofs.Fourier.CubicRatio.DeterminantCharts.RatioDeterminantCompactRank
public import DimensionGrowth.Proofs.Fourier.CubicRatio.BinaryCubics.RatioBinaryLineCompactRank

/-! The selected-character compact Leray criterion on the original charts of the count with a
plane in the base and the six-variable regular-pencil count. Both use the explicit projective
ratio curve. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.RatioLeray
open RatioChart EndpointOrthogonality BettiPhaseGraph EtaleCompactSections EtaleLinearHom DimensionGrowth.Fourier
  KummerSign EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 150000

variable {k : Type} [Field k] [Fintype k] {A : Type} [CommRing A] [Nontrivial A] [Algebra k A]
local notation "Ω" => Alg k
local notation "ι" => geometricCoefficientEmbedding
variable (U : Alg k) (nz : U ≠ 0) (c : Bool) [Algebra (ratioTorusSource U c) A]
    (J : TauCeti.Compactification (Spec.algebraMap (ratioTorusSource U c) A))
    (ψ : AddChar k ℂ) (r v : A) (et : Algebra.Etale A (Cover v))
local notation "S₀" => ratioTorusSource U c
local notation "O" => ↥(characterOrder (ι) ψ)
local notation "sign" => (extendCoeff (Spec (.of A)) (characterOrderMap (ι) ψ).toRingHom).obj (signSheaf v et (Integral k))
local notation "row" q:arg => (orderTraceDiagram (ι) ψ k r ⋙ tensorCoefficientRight (sign)) ⋙ chartCompactHigherImage J (O) q
local notation "Q" C:arg => (binaryDenominators C).Q

/-- Only the relative rows of the selected character are involved.
The relative surface bound leaves only rows through degree four.
The critical term uses the actual projective compactification of the
corresponding original ratio curve. -/
@[expose] def ratioSurfaceRowCutoff (u : ℕ) : Prop :=
  (∀ q > u, q ≤ 4 → IsZero ((Q (ℕᵒᵖ ⥤ ModSheaf (Spec (.of (S₀))) (O))).obj (row q))) ∧
    IsZero ((Q (ℕᵒᵖ ⥤ ModuleCat.{0} (O))).obj
      ((row u) ⋙ fourierCompactModuleFunctor (compactification U nz c).j (O) 2))

variable [Algebra (Alg k) A] [IsScalarTower (Alg k) (ratioTorusSource U c) A]

private theorem ratioCompactRank_zero (C : TauCeti.Compactification (Spec.algebraMap Ω A))
    (odd : ringChar k ≠ 2) (u : ℕ) (h : ratioSurfaceRowCutoff U nz c J ψ r v et u)
    (spatial : ∀ (T : ℕᵒᵖ ⥤ ModSheaf (Spec (.of A)) (O)),
      (∀ a, ∃ m : ℕ, (2^m : ℕ) • 𝟙 (T.obj a) = 0) →
      ∀ q > 4, IsZero (T ⋙ chartCompactHigherImage J (O) q))
    (d : ℕ) (hd : u+2 ≤ d) :
    compactTowerRank C.j (signedTower (k:=k) r v et) (ι) ψ d = 0 := by
  have := Deligne.geometricTwo_neZero odd
  let f := Spec.algebraMap (S₀) A
  let g := Spec.algebraMap Ω (S₀)
  have comp : f ≫ g = Spec.algebraMap Ω A := by
    change Spec.map _ ≫ Spec.map _ = _
    rw [←Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x ↦
      (IsScalarTower.algebraMap_apply Ω (S₀) A x).symm))
  let B := TauCeti.Compactification.ofHom C.j C.p (C.obj.ι_π.trans comp.symm)
  refine signedCompactRank_zero_of_curveRows r v et (ι) ψ f g J (compactification U nz c) B odd
    (compactification_dimension U nz c).le u ?_ h.2 d hd
  intro q hu
  by_cases hq : q ≤ 4
  · exact h.1 q hu hq
  · apply (Q _).map_isZero
    exact spatial _ (fun a ↦ ⟨a.unop,coefficientAnnihilator_map (tensorCoefficientRight (sign))
      (orderTraceDiagram_exponent (ι) ψ k r a.unop)⟩) q (by omega)

section Determinant
attribute [local irreducible] pencilPolynomial pencilNumerator pencilPhase
variable (P : Pencil (Alg k) 6) (ν : Vec (Alg k) 6) (l : Vec (Alg k) 2) (κ : Alg k)
local notation "d₁" => MvPolynomial.map (algebraMap Ω (S₀)) (pencilPolynomial P).det
local notation "B₁" => Localization.Away (d₁)
local notation "j₁" => algebraMap (Poly (S₀) 2) (B₁)
local notation "phase₁" => chartFraction (d₁) (C (lambda U c : S₀) *
  MvPolynomial.map (algebraMap Ω (S₀)) (pencilNumerator P ν l)) +
  (j₁) (C (algebraMap Ω (S₀) (-κ) * rho U c))
local notation "v₁" => (j₁) (d₁)
local notation "gnd" => ((algebraMap Ω (B₁)).comp (algebraMap k Ω)).toAlgebra
local notation "orig" => ratioPullback (dilation (determinantPencilFibre (k:=k) P ν l)) U κ c

omit [Fintype k] in
include nz in
/-- Nonvanishing of the original determinant polynomial suffices for
both Cartesian source rings to be domains. -/
theorem determinantRatio_domain (odd : ringChar k ≠ 2) (hd : (pencilPolynomial P).det ≠ 0) :
    IsDomain (B₁) := by
  let := ratioTorusSource_domain U nz (Deligne.geometricTwo_neZero odd).out c
  apply Localization.Away.isDomain
  intro h
  exact hd (MvPolynomial.map_injective _ (algebraMap Ω (S₀)).injective (h.trans (map_zero _).symm))

/-- The public cutoff for the determinant pencil, including the identically
zero determinant. A nonempty chart needs only its own selected row tests. -/
theorem determinantRatio_rank_zero_of_curveRows (odd : ringChar k ≠ 2) (u : ℕ)
    (J₁ : TauCeti.Compactification (Spec.algebraMap (S₀) (B₁)))
    (rows : ∀ hdet : (pencilPolynomial P).det ≠ 0,
      letI := determinantRatio_domain U nz c P odd hdet
      letI := gnd
      ∀ et : Algebra.Etale (B₁) (Cover (v₁)), ratioSurfaceRowCutoff U nz c J₁ ψ (phase₁) (v₁) et u)
    (d : ℕ) (hd : u+2 ≤ d) : referenceEtale.rank (orig) ψ 0 d = 0 := by
  by_cases hdet : (pencilPolynomial P).det = 0
  · exact determinantRatio_emptyRanks P ν l U κ c hdet ψ d
  let := determinantRatio_domain U nz c P odd hdet
  let := gnd
  obtain ⟨C,et,rank⟩ := determinantRatio_compactRanks P ν l U κ nz c odd ψ
  have two : IsUnit (2:S₀) := by simpa only [map_ofNat] using
    (Deligne.geometricTwo_neZero odd).out.isUnit.map (algebraMap Ω (S₀))
  exact (rank d).trans (ratioCompactRank_zero U nz c J₁ ψ (phase₁) (v₁) et C odd u (rows hdet et)
    (principalSpatialRows_above two (d₁) J₁) d hd)

end Determinant

section Binary
open CubicRatio
variable (P : Poly k 2) (a : k) (ha : a ≠ 0) (w : Vec (Alg k) 3)
local notation "aΩ" => algebraMap k Ω a
local notation "nzΩ" => (map_ne_zero (algebraMap k Ω)).mpr ha
local notation "S₂" => ratioTorusSource (aΩ) false
local notation "B₂" => Poly (S₂) 2
local notation "gnd₂" => ((algebraMap Ω (B₂)).comp (algebraMap k Ω)).toAlgebra
local notation "phase₂" => binaryLinePhase (aΩ) (geometric P) w

/-- The same selected-character Leray cutoff for the public binary cubic
phase over the original first ratio curve. -/
theorem binaryRatio_rank_zero_of_curveRows (deg : P.totalDegree ≤ 3) (odd : ringChar k ≠ 2)
    (u : ℕ) (J₂ : TauCeti.Compactification (Spec.algebraMap (S₂) (B₂)))
    (rows : letI := ratioTorusSource_domain (aΩ) (nzΩ) (Deligne.geometricTwo_neZero odd).out false
      letI := gnd₂
      ∀ et : Algebra.Etale (B₂) (Cover (1:B₂)), ratioSurfaceRowCutoff (aΩ) (nzΩ) false J₂ ψ (phase₂) 1 et u)
    (d : ℕ) (hd : u+2 ≤ d) : referenceEtale.rank (ratioPhase P a) ψ w d = 0 := by
  let := ratioTorusSource_domain (aΩ) (nzΩ) (Deligne.geometricTwo_neZero odd).out false
  let := gnd₂
  obtain ⟨C,et,rank⟩ := binaryLine_compactRanks P a ha w deg odd ψ
  have two : IsUnit (2:S₂) := by simpa only [map_ofNat] using
    (Deligne.geometricTwo_neZero odd).out.isUnit.map (algebraMap Ω (S₂))
  exact (rank d).trans (ratioCompactRank_zero (aΩ) (nzΩ) false J₂ ψ (phase₂) 1 et C odd u (rows et)
    (affineSpatialRows_above two J₂) d hd)

end Binary
end DimensionGrowth.RatioLeray
