/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.GoodReduction.ShiftReductionCertificates
public import DimensionGrowth.Proofs.Arithmetic.PrimeIdeals.NumberFieldPrimeEstimates
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.IntegralSections.SectionCongruenceBoxes

/-! One prime controls both the shifts that enter a subspace upon
reduction and the nonzero cubic values that vanish upon reduction. -/

public noncomputable section
open NumberField Filter
open scoped Classical
namespace DimensionGrowth

private theorem primeIncidence_sum {α : Type*} {K : Type} [Field K] [NumberField K]
    (S : Finset α) (P : Finset (Ideal (𝓞 K))) (R : α → Ideal (𝓞 K) → Prop)
    {B β H : ℝ} (big : 1 < B) (pos : 0 < β) (dyad : ∀ J ∈ P, J ∈ primeDyad K (B^β))
    (cert : ∀ x ∈ S, ∃ z : 𝓞 K, z ≠ 0 ∧ ((Ideal.span {z}).absNorm:ℝ) ≤ B^H ∧
      ∀ J ∈ P, R x J → z ∈ J) :
    ∑ J ∈ P, ((S.filter (fun x ↦ R x J)).card:ℝ) ≤ S.card*(H/β) := by
  classical
  have exchange : (∑ J ∈ P, (S.filter (fun x ↦ R x J)).card) =
      ∑ x ∈ S, (P.filter (R x)).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  have each (x) (hx : x ∈ S) : ((P.filter (R x)).card:ℝ) ≤ H/β := by
    obtain ⟨z,nz,bound,van⟩ := cert x hx
    let T := P.filter (R x)
    have sub : (T : Set _) ⊆ {J ∈ primeDyad K (B^β) | z ∈ J} := by
      intro J h
      obtain ⟨inP,hR⟩ := Finset.mem_filter.mp h
      exact ⟨dyad J inP,van J inP hR⟩
    have count := (shiftCertificate_primeCount big pos z nz bound).subset sub
    simpa only [Set.ncard_coe_finset,T] using count.2
  rw [← Nat.cast_sum,exchange,Nat.cast_sum]
  simpa using Finset.sum_le_sum each

/-- Each class of incidences is normalized by its own box size.
The pointwise norm bound may use a different certificate for every
point. A pool restricted to good primes is also admissible. -/
theorem shiftPrime_simultaneous {α γ : Type*} {K : Type} [Field K] [NumberField K]
    (S : Finset α) (T : Finset γ) (P : Finset (Ideal (𝓞 K))) (nonempty : P.Nonempty)
    (R : α → Ideal (𝓞 K) → Prop) (D : γ → Ideal (𝓞 K) → Prop)
    {B β H U V : ℝ} (big : 1 < B) (pos : 0 < β) (hH : 0 ≤ H) (hu : 0 < U) (hv : 0 < V)
    (su : (S.card:ℝ) ≤ U) (tv : (T.card:ℝ) ≤ V) (dyad : ∀ J ∈ P, J ∈ primeDyad K (B^β))
    (certS : ∀ x ∈ S, ∃ z : 𝓞 K, z ≠ 0 ∧ ((Ideal.span {z}).absNorm:ℝ) ≤ B^H ∧
      ∀ J ∈ P, R x J → z ∈ J)
    (certT : ∀ x ∈ T, ∃ z : 𝓞 K, z ≠ 0 ∧ ((Ideal.span {z}).absNorm:ℝ) ≤ B^H ∧
      ∀ J ∈ P, D x J → z ∈ J) :
    ∃ J ∈ P, ((S.filter (fun x ↦ R x J)).card:ℝ) ≤ (2*(H/β)/P.card)*U ∧
      ((T.filter (fun x ↦ D x J)).card:ℝ) ≤ (2*(H/β)/P.card)*V := by
  classical
  let f J : ℝ := (S.filter (fun x ↦ R x J)).card
  let g J : ℝ := (T.filter (fun x ↦ D x J)).card
  let a := H/β
  let m := 2*a/P.card
  have na : 0 ≤ a := div_nonneg hH pos.le
  have p : 0 < (P.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr nonempty)
  have fs : (∑ J ∈ P, f J)/U ≤ a := (div_le_iff₀ hu).mpr <|
    (primeIncidence_sum S P R big pos dyad certS).trans ((mul_le_mul_of_nonneg_right su na).trans_eq (mul_comm U a))
  have gs : (∑ J ∈ P, g J)/V ≤ a := (div_le_iff₀ hv).mpr <|
    (primeIncidence_sum T P D big pos dyad certT).trans ((mul_le_mul_of_nonneg_right tv na).trans_eq (mul_comm V a))
  have total : (∑ J ∈ P, (f J/U+g J/V)) ≤ ∑ _J ∈ P, m := by
    rw [Finset.sum_add_distrib,← Finset.sum_div,← Finset.sum_div,Finset.sum_const,nsmul_eq_mul]
    have pm : (P.card:ℝ)*m = 2*a := by dsimp only [m]; field_simp
    rw [pm]
    linarith
  obtain ⟨J,hJ,small⟩ := Finset.exists_le_of_sum_le nonempty total
  have pf : 0 ≤ f J/U := div_nonneg (Nat.cast_nonneg _) hu.le
  have pg : 0 ≤ g J/V := div_nonneg (Nat.cast_nonneg _) hv.le
  exact ⟨J,hJ,(div_le_iff₀ hu).mp ((le_add_of_nonneg_right pg).trans small),
    (div_le_iff₀ hv).mp ((le_add_of_nonneg_left pf).trans small)⟩

theorem shiftPool_count {K : Type} [Field K] [NumberField K] (n : ℕ) {I : Ideal (𝓞 K)}
    {B L : ℝ} (ni : I ≠ ⊥) (b : 0 ≤ B) (one : 1 ≤ L) (width : B/I.absNorm ≤ L) :
    CardBound (shiftPool (K := K) n I B) (((3:ℝ)^Module.finrank ℚ K)^n * L^n) := by
  classical
  have side : CardBound {z : 𝓞 K | z ∈ I ∧ integralWidth (z:K) B} (3^Module.finrank ℚ K*L) := by
    simpa using (idealCosetWidth_card I ni 0 B b).weaken
      (mul_le_mul_of_nonneg_left (max_le one width) (by positivity))
  have boxes := CardBound.pi (fun _ : Fin n ↦ side)
  apply (boxes.subset (fun h (hh : h ∈ shiftPool (K := K) n I B) i ↦
    ⟨hh.1 i,hh.2.1 i,hh.2.2 i⟩)).weaken
  rw [Fin.prod_const,mul_pow]

end DimensionGrowth
