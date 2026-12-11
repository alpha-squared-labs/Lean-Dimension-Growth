/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.PlaneCurveArcJets
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic

/-! Independence over the field of `q`-th powers follows from a single
smooth branch. No assertion on consecutive vanishing orders, ordinary
Wronskians or Frobenius classicality is required. -/

@[expose] public noncomputable section
open MvPolynomial
open scoped Classical Polynomial PowerSeries
namespace DimensionGrowth

variable {k : Type*} [Field k] [Fintype k]

/-- Below the size of the field, a Frobenius power has constant jet. -/
theorem planeSeries_frobeniusJet (w : k⟦X⟧) {M : ℕ} (small : M ≤ Fintype.card k) :
    PowerSeries.jet k M (w^(Fintype.card k)) =
      algebraMap k _ (PowerSeries.constantCoeff w) := by
  let a := PowerSeries.constantCoeff w
  obtain ⟨m,prime,card⟩ := FiniteField.card k (ringChar k)
  have : Fact (ringChar k).Prime := ⟨prime⟩
  have : CharP k⟦X⟧ (ringChar k) := charP_of_injective_algebraMap (algebraMap k k⟦X⟧).injective _
  have div : PowerSeries.X ∣ w-PowerSeries.C a := PowerSeries.X_dvd_iff.mpr (by simp [a])
  have d := pow_dvd_pow_of_dvd div (Fintype.card k)
  have diff : (w-PowerSeries.C a)^(Fintype.card k) = w^(Fintype.card k)-PowerSeries.C a := by
    rw [card,sub_pow_char_pow,←map_pow,←card,FiniteField.pow_card]
  rw [diff] at d
  apply sub_eq_zero.mp
  rw [←(PowerSeries.jet k M).commutes,←map_sub,PowerSeries.jet_eq_zero_iff]
  exact (pow_dvd_pow PowerSeries.X small).trans d

/-- Independence of initial `q`-jets over the residue field is sufficient
for independence of the functions over `q`-th powers in the power
series ring. -/
theorem planeSeries_frobenius_independent {ι : Type*} [Fintype ι] (u w : ι → k⟦X⟧)
    (ind : LinearIndependent k fun i ↦ PowerSeries.jet k (Fintype.card k) (u i))
    (some : ∃ i, w i ≠ 0) : (∑ i, u i*(w i)^(Fintype.card k)) ≠ 0 := by
  obtain ⟨i0,nz⟩ := some
  have ex : ∃ n : ℕ, ∃ i, PowerSeries.coeff n (w i) ≠ 0 := by
    by_contra! hz
    exact nz (PowerSeries.ext fun n ↦ (hz n i0).trans (by simp))
  let d := Nat.find ex
  obtain ⟨j,hj⟩ := Nat.find_spec ex
  have div (i : ι) : PowerSeries.X^d ∣ w i := PowerSeries.X_pow_dvd_iff.mpr (fun m hm ↦ by
    by_contra nonzero
    exact (Nat.find_min ex hm) ⟨i,nonzero⟩)
  choose z hz using div
  have unit : PowerSeries.constantCoeff (z j) ≠ 0 := by
    rw [show w j = _ from hz j] at hj
    simpa only [←show d=Nat.find ex from rfl,PowerSeries.coeff_X_pow_mul',
      le_refl,ite_true,Nat.sub_self,PowerSeries.coeff_zero_eq_constantCoeff_apply] using hj
  intro zero
  let q := Fintype.card k
  have reduced : (∑ i, u i*(z i)^q) = 0 := by
    apply (mul_eq_zero.mp (show (PowerSeries.X^d)^q * (∑ i, u i*(z i)^q)=0 from ?_)).resolve_left
      (pow_ne_zero _ (pow_ne_zero _ PowerSeries.X_ne_zero))
    rw [Finset.mul_sum,←zero]
    apply Finset.sum_congr rfl
    intro i _
    rw [hz i,mul_pow]
    ring
  have jets := congrArg (PowerSeries.jet k q) reduced
  rw [map_sum,map_zero] at jets
  have jpower (i : ι) : PowerSeries.jet k q ((z i)^q) = algebraMap k _ (PowerSeries.constantCoeff (z i)) :=
    planeSeries_frobeniusJet _ le_rfl
  have c (i : ι) : PowerSeries.constantCoeff (z i)=0 :=
    Fintype.linearIndependent_iff.mp ind (fun i ↦ PowerSeries.constantCoeff (z i)) (by
      simpa only [map_mul,jpower,Algebra.smul_def,mul_comm] using jets) i
  exact unit (c j)

/-- Bézout gives independent `q`-jets on every filtered piece of
degree `A` with `deg(F) A < q`. -/
theorem planeCurve_frobenius_independent {ι : Type*} [Fintype ι]
    (F : Poly k 2) (irr : Irreducible F) (γ : Poly k 2 →ₐ[k] k⟦X⟧)
    (param : ∃ z, γ z=PowerSeries.X) (on : γ F=0)
    (u w : ι → Poly k 2) (ind : LinearIndependent k fun i ↦ Ideal.Quotient.mkₐ k (Ideal.span {F}) (u i))
    (A : ℕ) (low : ∀ i, (u i).totalDegree ≤ A) (size : F.totalDegree*A < Fintype.card k)
    (some : ∃ i, ¬F ∣ w i) :
    ¬F ∣ ∑ i, u i*(w i)^(Fintype.card k) := by
  let E := (PowerSeries.jet k (Fintype.card k)).comp γ
  have jetInd : LinearIndependent k fun i ↦ E (u i) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c h i
    let U := ∑ i, c i • u i
    have degree : U.totalDegree ≤ A := totalDegree_finsetSum_le fun j _ ↦ (totalDegree_smul_le ..).trans (low j)
    have vd : F ∣ U := planeArc_jet_detects F U irr γ param on _ ((Nat.mul_le_mul_left _ degree).trans_lt size)
      (show E U=0 from by simpa only [U,map_sum,map_smul] using h)
    exact Fintype.linearIndependent_iff.mp ind c (by
      have eq := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr vd)
      simpa only [U,map_sum,map_smul] using (show Ideal.Quotient.mkₐ k (Ideal.span {F}) U = 0 from eq)) i
  obtain ⟨i,hw⟩ := some
  have nn : γ (w i) ≠ 0 := fun z ↦ hw (planeArc_kernel F _ irr γ param on z)
  have aux := planeSeries_frobenius_independent (fun j ↦ γ (u j)) (fun j ↦ γ (w j)) jetInd ⟨i,nn⟩
  rintro ⟨h,eq⟩
  apply aux
  simpa only [map_sum,map_mul,map_pow,on,zero_mul] using congrArg γ eq

end DimensionGrowth
