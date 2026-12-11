/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierIntegralPatternParameters

/-! Realizing a prescribed finite collection of polynomial tests by an
integral format which admits every zero pattern. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth.Fourier
set_option autoImplicit false

/-- The tests are exactly the chosen polynomials. Every zero mask is
available, including masks whose individual geometric cells are empty. -/
theorem integralFormat_of_polynomialTests {K : Type} [Field K] {n N : ℕ} (rows : Finset (Poly K n))
    (count : rows.card ≤ N) (degree : ∀ f ∈ rows,f.totalDegree ≤ N) :
    ∃ (s : IntegralPatternFormat (N+1)) (θ : IntegralPatternRing n (N+1) s →+* K),
      s.2 = Finset.univ ∧ ∃ e : Fin s.1.val ≃ rows,
        ∀ i,MvPolynomial.map θ (integralPatternTest s n i) = (e i).val := by
  classical
  let l : Fin ((N+1)*(N+1)+1) := ⟨rows.card,by nlinarith⟩
  let s : IntegralPatternFormat (N+1) := ⟨l,Finset.univ⟩
  let e : Fin s.1.val ≃ rows := rows.equivFin.symm
  let f (i : Fin s.1.val) := (e i).val
  refine ⟨s,Marmon.specializeCoefficients f,rfl,e,?_⟩
  exact fun i ↦ integralPatternTest_specialize s f (fun j ↦ (degree _ (e j).property).trans (Nat.le_succ _)) i

end DimensionGrowth.Fourier
