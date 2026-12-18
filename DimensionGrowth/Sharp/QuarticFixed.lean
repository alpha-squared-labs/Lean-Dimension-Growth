/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.IntegralSections.SectionValueHeight
import DimensionGrowth.Proofs.Arithmetic.Divisibility.IdealDivisors

public import DimensionGrowth.Sharp.QuarticContent
public import DimensionGrowth.Sharp.QuarticValue

/-! Quartic version of SectionFixedColumn.  -/

public noncomputable section
open NumberField MvPolynomial Module
namespace DimensionGrowth

private theorem columnNegativeWeight {v h q A α : ℝ} (hv : 0 < v) (hq : 0 < q)
    (hA : 0 < A) (hα : 0 ≤ α) (height : v ≤ A*h*q) :
    h^(-α) ≤ A^α*q^α*v^(-α) := by
  have split : v/(A*q) ≤ h := (div_le_iff₀ (mul_pos hA hq)).mpr (height.trans_eq (by ring))
  have mono := Real.rpow_le_rpow_of_nonpos (div_pos hv (mul_pos hA hq)) split (neg_nonpos.mpr hα)
  rw [Real.div_rpow hv.le (mul_pos hA hq).le, Real.rpow_neg (mul_pos hA hq).le, div_inv_eq_mul,
    Real.mul_rpow hA.le hq.le] at mono
  exact mono.trans_eq (by ring)

/-- Sum of the actual restricted-equation weights for every finite set of
triples in the original boxes over a fixed x with Q(x) nonzero.
Here v is the norm of (Q(x)); no power of NI remains in the small-ideal term. -/
theorem sectionQuartic_fixedFirstColumn (K : Type) [Field K] [NumberField K] (n : ℕ)
    {α η : ℝ} (hα : 0 < α) (small : α < 1/4) (hη : 0 < η) :
    ∃ C ≥ (1:ℝ), ∀ (F : Poly K (n+1)), F.IsHomogeneous 4 → ∀ (s : Kˣ)
      (Q : Poly (𝓞 K) (n+1)), MvPolynomial.map (algebraMap (𝓞 K) K) Q = (s:K) • F →
      Q.IsHomogeneous 4 → quarticGridContent Q ≠ ⊥ → ∀ x : Vec (𝓞 K) (n+1), eval x Q ≠ 0 →
      ∀ (J : ℝ) (L : Fin 3 → ℝ), 1 ≤ J → (∀ i, J ≤ L i) → ∀ S : Finset (Fin 3 → Vec (𝓞 K) (n+1)),
        (∀ y ∈ S, ∀ i j, integralWidth (y i j:K) (L i)) →
        let v : ℝ := (Ideal.span {eval x Q}).absNorm
        (∑ y ∈ S, (coeffHeight (restricted F (fun i j ↦ (((Fin.cons x y : Fin 4 → Vec (𝓞 K) (n+1)) i j):K))))^(-α)) ≤
          C*((quarticGridContent Q).absNorm:ℝ)^3 * v^η * (∏ i, L i)^(n+1) *
            (v^(-α) + J^(-9/16+η)) := by
  classical
  let θ := (1-α)/2
  have hθ : 0 < θ := by dsimp only [θ]; linarith
  obtain ⟨D, hD, smallBox⟩ := sectionQuartic_threeColumnIdeal K n hθ
  obtain ⟨G, hG, largeBox⟩ := sectionQuartic_threeColumnLargeContent K n hη
  obtain ⟨A, hA, height⟩ := quarticValueIdeal_height K
  obtain ⟨b, hb, divisorCount⟩ := idealDivisors_bound (finrank ℚ K) hη
  let R := max (D*A^α) G
  let C := max 1 (b*R)
  have hr : 1 ≤ R := hG.trans (le_max_right ..)
  refine ⟨C, le_max_left .., ?_⟩
  intro F hom s Q model hQ nQ x nx J L hJ wide S box v
  let P : Ideal (𝓞 K) := Ideal.span {eval x Q}
  let N : ℝ := (quarticGridContent Q).absNorm
  let V := (∏ i, L i)^(n+1)
  let z (y : Fin 3 → Vec (𝓞 K) (n+1)) : Fin 4 → Vec (𝓞 K) (n+1) := Fin.cons x y
  let key (y) := sectionValueIdeal Q (z y)
  let H (y) := coeffHeight (restricted F (fun i j ↦ (z y i j:K)))
  have nz : P ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp nx
  have pv : 0 < v := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp nz))
  have nn : 1 ≤ N := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp nQ))
  have n3 : N ≤ N^3 := le_self_pow₀ nn (by decide)
  have posV : 0 ≤ V := pow_nonneg (Finset.prod_nonneg (fun i _ ↦ zero_le_one.trans (hJ.trans (wide i)))) _
  have jpos := zero_lt_one.trans_le hJ
  have hp (y) : key y ∣ P := Ideal.dvd_iff_le.mpr ((key y).span_singleton_le_iff_mem.mpr
    (Ideal.subset_span (Set.mem_range_self (0 : Fin 4))))
  have divs := divisorCount K le_rfl P nz
  let ideals := divs.1.toFinset
  let fibre (I : Ideal (𝓞 K)) := S.filter (fun y ↦ key y = I)
  let triples (I : Ideal (𝓞 K)) := {y : Fin 3 → Vec (𝓞 K) (n+1) | ∀ i, y i ∈ sectionCongruenceColumn Q I (L i)}
  have inside (I) : (fibre I : Set _) ⊆ triples I := by
    intro y hy i
    obtain ⟨inS, eq⟩ := Finset.mem_filter.mp hy
    refine ⟨box y inS i, eq ▸ ?_⟩
    exact Ideal.subset_span (Set.mem_range_self i.succ)
  have size (I) {B : ℝ} (est : CardBound (triples I) B) : ((fibre I).card:ℝ) ≤ B := by
    simpa only [Set.ncard_coe_finset] using (Nat.cast_le.mpr (Set.ncard_le_ncard (inside I) est.1)).trans est.2
  let M := R*N^3*V
  have pm : 0 ≤ M := mul_nonneg (mul_nonneg (zero_le_one.trans hr) (pow_nonneg (zero_le_one.trans nn) _)) posV
  have each (I) (hI : I ∈ ideals) :
      ∑ y ∈ fibre I, (H y)^(-α) ≤ M*(v^(-α)+J^(-9/16+η)) := by
    have divisor := divs.1.mem_toFinset.mp hI
    have nI : I ≠ ⊥ := by rintro rfl; exact nz (zero_dvd_iff.mp divisor)
    let q : ℝ := I.absNorm
    have hq : 1 ≤ q := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp nI))
    by_cases smallI : q ≤ J
    · have weight (y) (hy : y ∈ fibre I) : (H y)^(-α) ≤ A^α*q^α*v^(-α) := by
        apply columnNegativeWeight pv (zero_lt_one.trans_le hq) (zero_lt_one.trans_le hA) hα.le
        have est := height F hom s Q model (z y) (by simpa [z] using nx)
        change v ≤ A*H y*((key y).absNorm:ℝ) at est
        rwa [(Finset.mem_filter.mp hy).2] at est
      have cnt : ((fibre I).card:ℝ) ≤ D*N*V*q^(θ-3/4) := size I
        (smallBox Q hQ nQ I nI L (fun i ↦ smallI.trans (wide i)))
      have two : q^(θ-3/4)*q^α ≤ 1 := by
        rw [← Real.rpow_add (zero_lt_one.trans_le hq)]
        apply Real.rpow_le_one_of_one_le_of_nonpos hq
        dsimp only [θ]; linarith
      have factor : D*A^α*N*V ≤ M := mul_le_mul_of_nonneg_right
        (mul_le_mul (le_max_left ..) n3 (zero_le_one.trans nn) (zero_le_one.trans hr)) posV
      have base : 0 ≤ D*A^α*N*V := mul_nonneg (mul_nonneg (mul_nonneg (zero_le_one.trans hD)
        (Real.rpow_nonneg (zero_le_one.trans hA) _)) (zero_le_one.trans nn)) posV
      calc
        _ ≤ ∑ _y ∈ fibre I, A^α*q^α*v^(-α) := Finset.sum_le_sum weight
        _ = ((fibre I).card:ℝ)*(A^α*q^α*v^(-α)) := by simp
        _ ≤ (D*N*V*q^(θ-3/4))*(A^α*q^α*v^(-α)) :=
          mul_le_mul_of_nonneg_right cnt (by positivity)
        _ = ((D*A^α*N*V)*(q^(θ-3/4)*q^α))*v^(-α) := by ring
        _ ≤ M*v^(-α) := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg pv.le _)
          exact (mul_le_of_le_one_right base two).trans factor
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Real.rpow_nonneg jpos.le _)) pm
    · have cnt := size I (largeBox Q hQ nQ I nI J L hJ (lt_of_not_ge smallI) wide)
      have weight (y) : (H y)^(-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (Height.one_le_mulHeight _) (by linarith)
      calc
        _ ≤ ∑ _y ∈ fibre I, (1:ℝ) := Finset.sum_le_sum (fun y _ ↦ weight y)
        _ = ((fibre I).card:ℝ) := by simp
        _ ≤ G*N^3*V*J^(-9/16+η) := cnt
        _ ≤ M*J^(-9/16+η) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg (zero_le_one.trans nn) _)) posV)
          (Real.rpow_nonneg jpos.le _)
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.rpow_nonneg pv.le _)) pm
  have card : (ideals.card:ℝ) ≤ b*v^η := by simpa only [ideals, ← Set.ncard_eq_toFinset_card] using divs.2
  have positive : 0 ≤ v^(-α)+J^(-9/16+η) := add_nonneg (Real.rpow_nonneg pv.le _) (Real.rpow_nonneg jpos.le _)
  calc
    _ = ∑ I ∈ ideals, ∑ y ∈ fibre I, (H y)^(-α) :=
      (Finset.sum_fiberwise_of_maps_to (fun y _ ↦ divs.1.mem_toFinset.mpr (hp y)) _).symm
    _ ≤ ∑ _I ∈ ideals, M*(v^(-α)+J^(-9/16+η)) := Finset.sum_le_sum each
    _ = (ideals.card:ℝ)*(M*(v^(-α)+J^(-9/16+η))) := by simp
    _ ≤ (b*v^η)*(M*(v^(-α)+J^(-9/16+η))) := mul_le_mul_of_nonneg_right card (mul_nonneg pm positive)
    _ = (b*R)*N^3*v^η*V*(v^(-α)+J^(-9/16+η)) := by dsimp only [M]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg (zero_le_one.trans nn) _))
      (Real.rpow_nonneg pv.le _)) posV) positive

end DimensionGrowth
