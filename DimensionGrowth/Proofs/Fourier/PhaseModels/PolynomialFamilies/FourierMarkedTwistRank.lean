/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricResidualEuler
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierTameTwistCohomology

/-! The first compact rank in the nonzero-frequency argument of the six-variable regular-pencil count,
on the marked geometric line with finite characteristic-two coefficients. -/
public noncomputable section
open AlgebraicGeometry Module Polynomial
open scoped Classical ENNReal
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier ArtinSchreierInfinity ArtinSchreierTwist KloostermanPolynomialCover
open FixedSquareEllipticOpen EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
variable {k S V : Type} [Field k] [Fintype k] [Field S] [Finite S] [CharP S 2]
  [AddCommGroup V] [Module S V] [FiniteDimensional S V]
  {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]
local notation "K" => Alg k
variable (P : Finset (Point (Alg k) 2)) (inf : kloostermanInfinity (Alg k) ∈ P)
local notation "j" => (coordinatePuncturedLine (K) P).ι
variable (O : P → ValuationSubring (GenericPoint (Alg k)))
  (above : ∀ x : P, (O x).comap (algebraMap (RatFunc (Alg k)) (GenericPoint (Alg k))) =
    (parameterPlace x.val).valuationSubring)
  (ρ : Representation S (GeometricGroup (Alg k)) V)
  (tame : ∀ t : ℝ, 0 < t → upperAt (RatFunc (Alg k)) (O ⟨_,inf⟩) t ≤ ρ.ker)
  (ψ : AddChar k S) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2)

include p inf O above ρ tame ψ nt odd
/-- The finite conductors and the degree of the twisting polynomial
determine the actual first rank. No Euler-characteristic identity is an input. -/
theorem GenericCurveLocalSystem.markedPolynomialTwist_firstRank
    (f : Polynomial (K)) (pos : 0 < f.natDegree) (cp : p.Coprime f.natDegree)
    {z : GenericPoint (K)} (root : z ^ Fintype.card k - z =
      algebraMap (RatFunc (K)) (GenericPoint (K)) (value f))
    {τ : Representation S (GeometricGroup (K)) V} (A : GenericCurveLocalSystem (K) (j) τ)
    (twist : ∀ g v, τ g v = (character ψ root g : S) • ρ g v) :
    (finrank S ((fourierCompactModuleFunctor (j) S 1).obj A.F) : ℝ) =
      (finrank S V : ℝ) * (P.card - 2) + ∑ x : P,
        if x.val = kloostermanInfinity (K) then (finrank S V : ℝ) * f.natDegree
        else (coefficientSwan (O x) ρ).toReal := by
  have : NeZero (2 : K) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (K))).mpr (Ring.two_ne_zero odd)⟩
  let e := coordinatePunctureEquiv (K) P
  let := Fintype.ofEquiv P e
  let x₀ : P := ⟨_,inf⟩
  have h := A.firstRank_of_polynomialTwist ψ nt f pos cp root ρ twist
    (fun y ↦ (e.symm y).val) (e x₀) (by simp [x₀]) (O ∘ e.symm) (fun y ↦ above (e.symm y))
    (fun y hy t ht ↦ by
      have eq : e.symm y = x₀ := Subtype.ext hy
      simpa only [Function.comp_apply,eq] using tame t ht)
    (A.markedEulerPoincare P O above τ odd)
  have count : Nat.card (punctures (K) (j)) = P.card := (Nat.card_congr e.symm).trans (by simp)
  rw [count] at h
  rw [← Equiv.sum_comp e] at h
  simpa only [Function.comp_apply,Equiv.symm_apply_apply] using h

/-- All nonzero geometric frequencies have the same first compact rank,
including when the untwisted system has wild finite punctures. -/
theorem markedLinearTwist_constantFirstRank :
    ∃ h : ℝ, ∀ (a : (K)) (ha : a ≠ 0) {z : GenericPoint (K)}
      (root : z ^ Fintype.card k - z =
        algebraMap (RatFunc (K)) (GenericPoint (K)) (value (Polynomial.C a * Polynomial.X)))
      {τ : Representation S (GeometricGroup (K)) V} (A : GenericCurveLocalSystem (K) (j) τ),
      (∀ g v, τ g v = (character ψ root g : S) • ρ g v) →
      (finrank S ((fourierCompactModuleFunctor (j) S 1).obj A.F) : ℝ) = h := by
  refine ⟨(finrank S V : ℝ) * (P.card - 2) + ∑ x : P,
    if x.val = kloostermanInfinity (K) then (finrank S V : ℝ) else (coefficientSwan (O x) ρ).toReal,?_⟩
  intro a ha z root τ A twist
  have deg : (Polynomial.C a * Polynomial.X).natDegree = 1 := by rw [natDegree_C_mul ha,natDegree_X]
  simpa only [deg,Nat.cast_one,mul_one] using
    A.markedPolynomialTwist_firstRank (p := p) P inf O above ρ tame ψ nt odd (Polynomial.C a * Polynomial.X)
      (by rw [deg]; decide) (by rw [deg]; exact Nat.coprime_one_right _) root twist

end DimensionGrowth.Fourier
