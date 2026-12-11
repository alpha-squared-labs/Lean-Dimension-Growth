/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Specialization.GeometricOpenPhaseRank
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveStalkSupport

/-! All degrees of the original untwisted curve stalk agree with the
regular-character tower at the original geometric parameter and frequency. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Module
namespace DimensionGrowth
open FourierConstructibleCurve EllipticArtinSchreier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Twists
variable {k : Type} [Field k] [Fintype k] {p n m b : ℕ} (T : Twists k p n m)
  (size : T.size b) (z : Vec (Alg k) p) (w : Vec (Alg k) m) (dim : affineDim (T.domain z) = 1)

/-- Freeze the geometric parameter and frequency, retaining the polynomial
and the original Kummer unit in the original source coordinates. -/
def frozenPolynomialPhase : Phase k 0 n where
  domain _ := T.domain z
  value _ x := eval x (T.phasePolynomial z w)
  unit _ x := eval (Fin.append z x) (geometric T.unit)

omit [Fintype k] in
theorem family_geometricFibre_eq_frozen :
    T.family.geometricFibre (Fin.append z w) = T.frozenPolynomialPhase z w := by
  have a : front (Fin.append z w) = z := funext (Fin.append_left z w)
  have c : back (Fin.append z w) = w := funext (Fin.append_right z w)
  simp only [Phase.geometricFibre,Twists.family,frozenPolynomialPhase,a,c,T.phasePolynomial_eval]

def curveOpenPhaseModel : OpenPhaseModel (T.domain z) (fun x ↦ eval x (T.phasePolynomial z w)) where
  inhabitedDomain := by
    by_contra! empty
    rw [empty,affineDim,vanishingIdeal_empty,ringKrullDim_eq_bot_of_subsingleton] at dim
    exact WithBot.bot_ne_coe dim
  locus := T.curveOpen size z dim.le
  membership := affinePoint_mem _ ⟨b,T.baseFibre_complexity size z⟩ dim.le
  phase := Ideal.Quotient.mk _ (T.phasePolynomial z w)
  evaluation_eq := fun _ _ ↦ rfl

theorem geometricOpenRanks_curve (E : EtaleData) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (unit : T.unit = 1) (i : ℕ) :
    (E.withGeometricOpenRanks ι).rank T.family ψ (Fin.append z w) i =
      finrank Coeff (T.curveAdicCohomology size z w dim ι ψ i) := by
  rw [geometricOpenRanks_fibre E ι k (p+m) n T.family ψ (Fin.append z w) i, T.family_geometricFibre_eq_frozen]
  apply geometricOpenRanks_eq E ι (T.frozenPolynomialPhase z w) ψ 0 i _ (T.curveOpenPhaseModel size z w dim)
  intro x _
  simp [frozenPolynomialPhase,unit,geometric]

end Twists

theorem geometricOpenRanks_curveComparison (E : EtaleData) (ι : Coeff →+* ℂ) :
    FourierCurveTopStalkComparison (E.withGeometricOpenRanks ι) := by
  apply FourierCurveTopStalkComparison.of_rank_eq_finrank
  intro k _ _ _ b p n m T ψ _ size unit _ z w dim
  exact ⟨ι,T.geometricOpenRanks_curve size z w dim E ι ψ unit 2⟩

/-- Uniform vanishing in all degrees at least two, outside the original
phase-level exception, without any finiteness hypothesis on the output map. -/
theorem geometricOpenRanks_curveVanishing (E : EtaleData) (ι : Coeff →+* ℂ) (b : ℕ) :
    ∃ p₀, ∀ (k : Type) [Field k] [Fintype k], p₀ < ringChar k →
      ∀ (p n m : ℕ) (T : Twists k p n m), T.size b → T.unit = 1 →
        ∀ z w, affineDim (T.domain z) = 1 → w ∉ T.levelExceptions 1 z →
          ∀ ψ : AddChar k ℂ, ψ ≠ 1 → ∀ d : ℕ,
            (E.withGeometricOpenRanks ι).rank T.family ψ (Fin.append z w) (d+2) = 0 := by
  obtain ⟨p₀,h⟩ := fourier_uniformOriginalCurveAdic b
  refine ⟨p₀,?_⟩
  intro k _ _ good p n m T size unit z w dim off ψ nt d
  rw [T.geometricOpenRanks_curve size z w dim E ι ψ unit]
  have := ModuleCat.isZero_iff_subsingleton.mp (h k good p n m T size z w dim off ι ψ nt d)
  exact finrank_zero_of_subsingleton

end DimensionGrowth
