/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiSeparatedTorusDegrees
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiQuadraticCoordinateCover

/-! The square-root cover reduces the arithmetic part of uniform BETTI to
additive phases on tori. Separated phases already satisfy the required
estimate, even when the number of coordinates is unbounded. -/
@[expose] public noncomputable section
open MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph

/-- The remaining pure toric estimate for phases with no separated
presentation of the prescribed degree. -/
def NonseparatedPureTorusDegrees (d : ℕ) : Prop :=
  ∀ (k : Type) [Field k] [Fintype k] (ψ : AddChar k ℂ), ψ≠1 → ringChar k≠2 →
    ∀ D, D<ringChar k → ∀ (J : Type) [Fintype J], Fintype.card J=d →
      ∀ f : MvPolynomial J k, f.totalDegree≤D →
      (¬∃ g : J → Poly k 1, (∀ i,(g i).totalDegree≤D) ∧ f=separatedPhase g) →
      PhaseEulerDegreeBound (torusExtensionTrace ψ f none) (D^d)

variable (residual : ∀ d,2≤d → NonseparatedPureTorusDegrees d)
    {k : Type} [Field k] [Fintype k] (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)

include residual nt odd in
theorem pureTorus_eulerDegree {J : Type} [Fintype J] (f : MvPolynomial J k) (D : ℕ)
    (large : D<ringChar k) (deg : f.totalDegree≤D) :
    PhaseEulerDegreeBound (torusExtensionTrace ψ f none) (D^Fintype.card J) := by
  by_cases low : Fintype.card J<2
  · have h : TorusEulerDegrees (Fintype.card J) := by
      rcases Nat.lt_succ_iff_lt_or_eq.mp low with zero | one
      · rw [show Fintype.card J=0 by omega]; exact pointTorus_eulerDegree
      · rw [one]; exact lineTorus_eulerDegree
    exact h k ψ nt odd D large J rfl f none deg
  by_cases sep : ∃ g : J → Poly k 1, (∀ i,(g i).totalDegree≤D) ∧ f=separatedPhase g
  · obtain ⟨g,h,rfl⟩ := sep
    exact separatedTorus_eulerDegree ψ nt odd D large g none h
  exact residual _ (by omega) k ψ nt odd D large J rfl f deg sep

include residual nt odd in
theorem pureAffine_eulerDegree {d : ℕ} (f : Poly k d) (D : ℕ) (large : D<ringChar k) (deg : f.totalDegree≤D) :
    PhaseEulerDegreeBound (affineExtensionTrace ψ f none) ((D+1)^d) := by
  rw [affineExtensionTrace_eq_tori]
  have piece (s : Finset (Fin d)) : PhaseEulerDegreeBound (coordinateTorusTrace ψ f none s) (D^s.card) := by
    simpa only [coordinateTorusTrace,Fintype.card_coe] using pureTorus_eulerDegree residual ψ nt odd
      (coordinateSection s f) D large ((coordinateSection_degree s f).trans deg)
  have b := PhaseEulerDegreeBound.sum univ _ _ (fun s _ ↦ piece s)
  have powers : (∑ s : Finset (Fin d),D^s.card)=(D+1)^d := by
    simpa using (Finset.prod_add_one (s:=(univ : Finset (Fin d))) (f:=fun _ ↦ D)).symm
  rwa [powers] at b

include residual nt odd in
theorem affineEulerDegree_of_pureTori {d : ℕ} (pos : 0<d) (f : Poly k d) (u : Option (Fin d))
    (D : ℕ) (large : D*2<ringChar k) (deg : f.totalDegree≤D) :
    PhaseEulerDegreeBound (affineExtensionTrace ψ f u) ((2*(D*2+1))^d) := by
  have base := pureAffine_eulerDegree residual ψ nt odd f D (by omega) deg
  cases u with
  | none => exact base.congr_pos (fun _ ↦ rfl) (Nat.pow_le_pow_left (by omega) _)
  | some j =>
    rw [squareCoordinate_extensionTrace ψ odd]
    have square := pureAffine_eulerDegree residual ψ nt odd (squareCoordinate j f) (D*2) large
      ((squareCoordinate_degree j f).trans (Nat.mul_le_mul_right 2 deg))
    apply (square.sub base).congr_pos (fun _ ↦ rfl)
    have a := Nat.pow_le_pow_left (show D+1≤D*2+1 by omega) d
    have b : 2≤2^d := by simpa using Nat.pow_le_pow_right (n:=2) (by decide) (show 1≤d by omega)
    rw [mul_pow]
    exact (Nat.add_le_add_left a _).trans ((two_mul _).symm.le.trans (Nat.mul_le_mul_right _ b))

end DimensionGrowth.BettiPhaseGraph
