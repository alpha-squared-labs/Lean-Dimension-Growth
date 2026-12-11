/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiPolynomialSaturation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.MvPolynomial.Degrees

/-! Equations of bounded degree for closures of affine charts,
uniform in the coefficient field and all input coefficients. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth.BettiPhaseGraph

private def exponentBox (n d : ℕ) : Finset (Fin n →₀ ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range (d + 1)).map
    Finsupp.equivFunOnFinite.symm.toEmbedding

private abbrev Parameters (n m d : ℕ) :=
  MvPolynomial (Option (Fin m) × ↥(exponentBox n d)) ℤ

private def universalTest (n m d : ℕ) (j : Option (Fin m)) :
    MvPolynomial (Fin n) (Parameters n m d) :=
  ∑ e : ↥(exponentBox n d), monomial e.val (X (j, e))

private def readCoefficients {k : Type} [Field k] {n m d : ℕ}
    (F : Option (Fin m) → MvPolynomial (Fin n) k) : Parameters n m d →+* k :=
  eval₂Hom (Int.castRingHom k) (fun t ↦ (F t.1).coeff t.2.val)

private theorem specializeTest {k : Type} [Field k] {n m d : ℕ}
    (F : Option (Fin m) → MvPolynomial (Fin n) k) (j) (degree : (F j).totalDegree ≤ d) :
    MvPolynomial.map (readCoefficients (d := d) F) (universalTest n m d j) = F j := by
  classical
  have sub : (F j).support ⊆ exponentBox n d := by
    intro v hv
    refine Finset.mem_map.mpr ⟨(v : Fin n → ℕ), Fintype.mem_piFinset.mpr (fun i ↦ ?_), ?_⟩
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le
        ((monomial_le_degreeOf i hv).trans ((degreeOf_le_totalDegree _ _).trans degree)))
    · exact Finsupp.equivFunOnFinite.symm_apply_apply v
  rw [universalTest, map_sum]
  simp only [map_monomial, readCoefficients, eval₂Hom_X']
  rw [Finset.sum_coe_sort (f := fun v ↦ monomial v ((F j).coeff v))]
  exact (Finset.sum_subset sub fun v _ hv ↦ by
    rw [notMem_support_iff.mp hv, map_zero]).symm.trans (support_sum_monomial_coeff _)

/-- In n variables, the closure of m equations and one inequation,
all of degree at most d, has uniformly many defining equations of
uniformly bounded degree. The equality holds at every prime point. -/
theorem uniformChartClosure (n m d : ℕ) :
    ∃ b : ℕ, ∀ (k : Type) [Field k] (E : Fin m → MvPolynomial (Fin n) k)
      (g : MvPolynomial (Fin n) k), (∀ i, (E i).totalDegree ≤ d) → g.totalDegree ≤ d →
      ∃ T : Finset (MvPolynomial (Fin n) k), T.card ≤ b ∧ (∀ p ∈ T, p.totalDegree ≤ b) ∧
        closure (PrimeSpectrum.zeroLocus (Set.range E) ∩ (PrimeSpectrum.basicOpen g : Set _)) =
          PrimeSpectrum.zeroLocus (T : Set _) := by
  classical
  let I := Ideal.span (Set.range (fun i : Fin m ↦ universalTest n m d (some i)))
  obtain ⟨b, good⟩ := polynomialSaturation_uniform I (universalTest n m d none)
  refine ⟨b, fun k _ E g dE dg ↦ ?_⟩
  let F (j : Option (Fin m)) := j.elim g E
  let φ := readCoefficients (d := d) F
  have spec (j) : MvPolynomial.map φ (universalTest n m d j) = F j :=
    specializeTest F j (by cases j with | none => exact dg | some i => exact dE i)
  obtain ⟨T, size, degree, eq⟩ := good k φ
  have hI : I.map (MvPolynomial.map φ) = Ideal.span (Set.range E) := by
    dsimp only [I]
    rw [Ideal.map_span, ← Set.range_comp]
    congr 2
    funext i
    exact spec (some i)
  rw [hI, spec none] at eq
  change Ideal.span (T : Set _) = principalSaturation (Ideal.span (Set.range E)) g at eq
  refine ⟨T, size, degree, ?_⟩
  rw [← PrimeSpectrum.zeroLocus_span (Set.range E), closure_polynomialChart, ← eq]
  exact PrimeSpectrum.zeroLocus_span _

end DimensionGrowth.BettiPhaseGraph
