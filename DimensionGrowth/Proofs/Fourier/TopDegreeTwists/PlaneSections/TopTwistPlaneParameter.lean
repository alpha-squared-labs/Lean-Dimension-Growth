/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.PlaneSections.TopTwistPlaneCoverOpen
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.ResidualQuadricPencil
import all DimensionGrowth.Proofs.WeilTheory.PolynomialSums.UnivariatePolynomialWeil
import TauCeti.RingTheory.Etale.AdjoinRoot
import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-! Invert the leading coefficient and the resultant with the first
partial derivative. This deletes a bounded number of parameter values
and makes projection onto the original phase finite étale. -/

@[expose] public noncomputable section
open Polynomial
open scoped Classical
namespace DimensionGrowth.PlanePhaseCover
variable {K : Type} [Field K]

def denominator (f : K[X][X]) : K[X] := f.leadingCoeff * f.resultant f.derivative

theorem denominator_ne_zero {f : K[X][X]} (irr : Irreducible f) (pos : 0 < f.natDegree)
    (small : f.natDegree < ringChar K) : denominator f ≠ 0 := by
  let ι := algebraMap K[X] (RatFunc K)
  have inj : Function.Injective ι := IsFractionRing.injective _ _
  have frac := ((irr.isPrimitive pos.ne').irreducible_iff_irreducible_map_fraction_map (K := RatFunc K)).mp irr
  have sep : (f.map ι).Separable := frac.separable_of_not_dvd (by
    rw [natDegree_map_eq_of_injective inj, ← Algebra.ringChar_eq K (RatFunc K)]
    exact Nat.not_dvd_of_pos_of_lt pos small)
  apply mul_ne_zero (leadingCoeff_ne_zero.mpr irr.ne_zero)
  intro zero
  have eq := congrArg ι zero
  rw [← resultant_map_map, ← derivative_map] at eq
  simp only [map_zero, ←natDegree_map_eq_of_injective inj f,
    ←natDegree_map_eq_of_injective inj f.derivative, ←derivative_map] at eq
  exact (resultant_eq_zero_iff.mp eq).2 sep

theorem denominator_degree (G : Poly K 2) : (denominator (iterated K G)).natDegree ≤
    (2 * G.totalDegree + 1) * G.totalDegree := by
  let f := iterated K G
  have deg : f.natDegree = G.degreeOf 0 := iterated_degree G
  have coeff (i : ℕ) : (f.coeff i).natDegree ≤ G.totalDegree := by
    let c := ((MvPolynomial.finSuccEquiv K 1) G).coeff i
    have eq : f.coeff i = MvPolynomial.uniqueAlgEquiv K (Fin 1) c := coeff_map ..
    rw [eq, ←scalarPolynomial_degree, AlgEquiv.symm_apply_apply]
    by_cases hc : c = 0
    · simp [hc]
    exact (Nat.le_add_right ..).trans (MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le G i hc)
  have dc (i : ℕ) : (f.derivative.coeff i).natDegree ≤ G.totalDegree := by
    rw [coeff_derivative]
    exact natDegree_mul_le.trans (by simpa using coeff (i+1))
  have dr : (f.resultant f.derivative).natDegree ≤ (f.natDegree + f.derivative.natDegree) * G.totalDegree := by
    apply minorDegree
    intro i j
    by_cases hj : j.val < f.natDegree
    · rw [sylvester_apply_of_lt _ _ _ _ hj]
      split_ifs <;> simp [dc]
    · rw [sylvester_apply_of_le _ _ _ _ (Nat.le_of_not_gt hj)]
      split_ifs <;> simp [coeff]
  have l := coeff f.natDegree
  have dx := deg.trans_le (MvPolynomial.degreeOf_le_totalDegree G 0)
  have dy := (natDegree_derivative_le f).trans (Nat.sub_le ..)
  apply natDegree_mul_le.trans
  have cap := Nat.mul_le_mul_right G.totalDegree (show f.natDegree + f.derivative.natDegree ≤ 2 * G.totalDegree by omega)
  exact (Nat.add_le_add l (dr.trans cap)).trans_eq (by ring)

theorem finiteEtale_invert_denominator {f : K[X][X]} (pos : 0 < f.natDegree)
    (nz : denominator f ≠ 0) :
    let S := Localization.Away (denominator f)
    let g := f.map (algebraMap K[X] S)
    Module.Finite S (AdjoinRoot g) ∧ Algebra.Etale S (AdjoinRoot g) := by
  let S := Localization.Away (denominator f)
  let ι := algebraMap K[X] S
  let g := f.map ι
  let : IsDomain S := Localization.Away.isDomain nz
  have inj : Function.Injective ι := IsLocalization.injective S (powers_le_nonZeroDivisors_of_noZeroDivisors nz)
  have lc : IsUnit g.leadingCoeff := by
    rw [show g = f.map ι from rfl, leadingCoeff_map_of_injective inj]
    exact IsLocalization.Away.isUnit_of_dvd (denominator f) (dvd_mul_right ..)
  have unit : IsUnit (ι (f.resultant f.derivative)) :=
    IsLocalization.Away.isUnit_of_dvd (denominator f) (dvd_mul_left ..)
  obtain ⟨a,b,_,_,bezout⟩ := exists_mul_add_mul_eq_C_resultant f f.derivative le_rfl le_rfl (Or.inl pos.ne')
  have sep : g.Separable := by
    refine ⟨C (↑unit.unit⁻¹ : S) * a.map ι, C (↑unit.unit⁻¹ : S) * b.map ι, ?_⟩
    have h := congrArg (Polynomial.map ι) bezout
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ←derivative_map] at h
    rw [mul_assoc, mul_assoc, ←mul_add, mul_comm (a.map ι), mul_comm (b.map ι)]
    change C _ * (f.map ι * a.map ι + (f.map ι).derivative * b.map ι) = 1
    rw [h, ←C_mul, IsUnit.val_inv_mul, C_1]
  let m := lc.unit⁻¹ • g
  have mon : m.Monic := monic_of_isUnit_leadingCoeff_inv_smul lc
  have assoc : Associated g m := by
    dsimp only [m]
    rw [Units.smul_def, Polynomial.smul_eq_C_mul]
    exact associated_unit_mul_right _ _ (lc.unit⁻¹.isUnit.map C)
  let e := AdjoinRoot.mapAlgEquiv (AlgEquiv.refl (R := S) (A₁ := S)) g m
    (by simpa using assoc)
  let : Module.Finite S (AdjoinRoot m) := mon.finite_adjoinRoot
  let : Algebra.Etale S (AdjoinRoot m) := mon.etale_adjoinRoot_iff.mpr (assoc.separable sep)
  exact ⟨Module.Finite.equiv e.symm.toLinearEquiv, Algebra.Etale.of_equiv e.symm⟩

end DimensionGrowth.PlanePhaseCover
