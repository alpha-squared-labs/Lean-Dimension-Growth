/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.Descent.RatioScalarPolynomialRanks
public import DimensionGrowth.Proofs.Fourier.CubicRatio.Descent.RatioManuscriptScalarRows

/-! For the two original ratio computations the individual public
reference ranks over the algebraic closure imply uniform vanishing of
the chosen character's higher row on the corresponding ratio curve. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.RatioLeray
open RatioChart CubicRatio BettiPhaseGraph EllipticArtinSchreier KummerSign
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 180000
attribute [local irreducible] pencilPolynomial pencilNumerator pencilPhase
variable {k : Type} [Field k] [Fintype k] [Algebra k (LaurentPolynomial (Alg k))]
    [IsScalarTower k (Alg k) (LaurentPolynomial (Alg k))]
local notation "K" => Alg k
local notation "R" => LaurentPolynomial (K)
local notation "ι" => geometricCoefficientEmbedding
variable (U : Alg k) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2)
local notation "lift" F:arg => MvPolynomial.map (LaurentPolynomial.C : (K) →+* (R)) F

section Binary
variable (P : Poly (Alg k) 2) (w : Vec (Alg k) 3)
local notation "S₂" => ratioTorusSource U false
local notation "F" v:arg => C (v:K) * P + (C (w 0)*X 0 + C (w 1)*X 1 : Poly (K) 2)
include odd in
/-- The original `Claim.cubicRatio` relative row on λρ(1−ρ)=U vanishes whenever its
public plane ranks at all nonzero geometric scalars vanish in that degree. -/
theorem binaryUpperRow_of_publicScalarRanks [Nontrivial (ratioTorusSource U false)]
    (J : TauCeti.Compactification (Spec.algebraMap (R) (Poly (R) 2)))
    (L : TauCeti.Compactification (Spec.algebraMap (S₂) (Poly (S₂) 2)))
    (et : Algebra.Etale (Poly (R) 2) (Cover (1:Poly (R) 2)))
    (et' : Algebra.Etale (Poly (S₂) 2) (Cover (1:Poly (S₂) 2))) (q : ℕ)
    (van : ∀ v : (Alg k)ˣ, referenceEtale.rank (geometricPolynomialPhase Set.univ (F v)) ψ 0 q = 0) :
    signedRowVanishes L (ι) ψ (binaryLinePhase U P w) 1 et' q := by
  apply binaryUpperRow_of_torus U (ι) ψ P w J L et et' q
  apply binaryTorusRow_of_scalarRanks (ι) ψ odd P w J et q
  intro v
  obtain ⟨M,sg,rank⟩ := binaryPolynomial_scalarRanks (F v) odd ψ
  exact ⟨M,sg,(rank q).symm.trans (van v)⟩
end Binary

section Determinant
variable (c : Bool) (P : Pencil (Alg k) 6) (ν : Vec (Alg k) 6) (l : Vec (Alg k) 2) (κ : Alg k)
local notation "S" => ratioTorusSource U c
local notation "D" => (pencilPolynomial P).det
local notation "N" => pencilNumerator P ν l
local notation "d₀" => lift (D)
local notation "d₁" => MvPolynomial.map (algebraMap (K) (S)) (D)
local notation "A₀" => Localization.Away (d₀)
local notation "A₁" => Localization.Away (d₁)
local notation "j₀" => algebraMap (Poly (R) 2) (A₀)
local notation "j₁" => algebraMap (Poly (S) 2) (A₁)
local notation "r₁" => chartFraction (d₁) (C (lambda U c : S) * MvPolynomial.map (algebraMap (K) (S)) (N)) +
  (j₁) (C (algebraMap (K) (S) (-κ)*rho U c))
include odd in
/-- On either original `Claim.sixVariableRegularPencil` determinant chart, the global upper row follows
from the public ranks of the unpulled determinant dilation at nonzero scalars. -/
theorem determinantUpperRow_of_publicScalarRanks (nz : (pencilPolynomial P).det ≠ 0)
    [Nontrivial (A₀)] [Nontrivial (A₁)] (J : TauCeti.Compactification (determinantTorusProjection P))
    (L : TauCeti.Compactification (Spec.algebraMap (S) (A₁)))
    (et : Algebra.Etale (A₀) (Cover ((j₀) (d₀)))) (et' : Algebra.Etale (A₁) (Cover ((j₁) (d₁)))) (q : ℕ)
    (van : ∀ v : (Alg k)ˣ, referenceEtale.rank (dilation (determinantPencilFibre P ν l)) ψ ![(v:K)] q = 0) :
    signedRowVanishes L (ι) ψ (r₁) ((j₁) (d₁)) et' q := by
  have := Localization.Away.isDomain nz
  apply determinantUpperRow_of_torus U (ι) ψ c P ν l κ J L et et' q
  apply principalTorusRow_of_scalarRanks (ι) ψ odd (D) (N) nz J et q
  intro v
  obtain ⟨M,sg,rank⟩ := determinantDilation_scalarRanks P ν l nz v odd ψ
  exact ⟨M,sg,(rank q).symm.trans (van v)⟩
end Determinant
end DimensionGrowth.RatioLeray
