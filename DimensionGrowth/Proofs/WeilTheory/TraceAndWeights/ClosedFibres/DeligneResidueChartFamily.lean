/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DelignePolynomialChartFamily

/-! Realization of a finite polynomial system over the coordinate field as the
fibre of a bounded, descended family of signed phases over the original field. -/
@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth.Deligne
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] {m n : ℕ} (t : Vec (Alg k) m)
variable (eqs : List (Poly (parameterResidueField t) n)) (P U : Poly (parameterResidueField t) n)

def parameterPolynomial (q : Poly (parameterResidueField t) n) : Poly k (m+n) := (exists_parameterFamilyPolynomial t q).choose

theorem parameterPolynomial_eval (q : Poly (parameterResidueField t) n) (x : Vec (Alg k) n) :
    eval (Fin.append t x) (geometric (parameterPolynomial t q)) = eval₂Hom (parameterResidueField t).val.toRingHom x q := by
  rw [geometric, ← eval₂_eq_eval_map]
  exact (exists_parameterFamilyPolynomial t q).choose_spec x

def residueChartPhase : Phase k m n :=
  polynomialChartPhase (m:=m) (n:=n) (eqs.map (parameterPolynomial (n:=n) t)) (parameterPolynomial t P) (parameterPolynomial t U)


theorem residueChartPhase_definedOver : (residueChartPhase t eqs P U).definedOver := polynomialChartPhase_definedOver (m:=m) (n:=n) _ _ _

theorem residueChartPhase_bounded : ∃ b, (residueChartPhase t eqs P U).bounded b := polynomialChartPhase_bounded ..

theorem residueChartPhase_values (x : Vec (Alg k) n) :
    (residueChartPhase t eqs P U).value t x = eval₂Hom (parameterResidueField t).val.toRingHom x P ∧
      (residueChartPhase t eqs P U).unit t x = eval₂Hom (parameterResidueField t).val.toRingHom x U :=
  ⟨parameterPolynomial_eval t P x,parameterPolynomial_eval t U x⟩

theorem residueChartPhase_mem (x : Vec (Alg k) n) :
    x ∈ (residueChartPhase t eqs P U).domain t ↔ (∀ q ∈ eqs, eval₂Hom (parameterResidueField t).val.toRingHom x q = 0) ∧
      eval₂Hom (parameterResidueField t).val.toRingHom x U ≠ 0 := by
  change ((∀ q ∈ eqs.map (parameterPolynomial (n:=n) t), eval (Fin.append t x) (geometric q) = 0) ∧ _) ↔ _
  simp only [List.forall_mem_map,parameterPolynomial_eval]

/-- The extra global nonvanishing test has no effect on closedness at the
chosen parameter when it follows there from the equations. -/
theorem residueChartPhase_closed
    (unit : ∀ x : Vec (Alg k) n, (∀ q ∈ eqs, eval₂Hom (parameterResidueField t).val.toRingHom x q = 0) →
        eval₂Hom (parameterResidueField t).val.toRingHom x U ≠ 0) :
    zeroLocus (Alg k) (vanishingIdeal (Alg k) ((residueChartPhase t eqs P U).domain t)) = (residueChartPhase t eqs P U).domain t := by
  apply Set.Subset.antisymm _ (zeroLocus_vanishingIdeal_le _)
  intro x hx
  apply (residueChartPhase_mem t eqs P U x).mpr
  suffices eq : ∀ p ∈ eqs, eval₂Hom (parameterResidueField t).val.toRingHom x p = 0 from ⟨eq,unit x eq⟩
  intro p hp
  let f := MvPolynomial.map (parameterResidueField t).val.toRingHom p
  have ev (y : Vec (Alg k) n) : eval₂Hom (parameterResidueField t).val.toRingHom y p = eval y f :=
    eval₂_eq_eval_map ..
  rw [ev]
  exact hx f fun y hy ↦ (ev y).symm.trans (((residueChartPhase_mem t eqs P U y).mp hy).1 p hp)

end DimensionGrowth.Deligne
