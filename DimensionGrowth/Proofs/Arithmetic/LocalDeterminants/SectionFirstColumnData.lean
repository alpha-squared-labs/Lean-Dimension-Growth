/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.LocalDeterminants.SectionFixedColumn
import DimensionGrowth.Proofs.Arithmetic.Divisibility.RectangularDivisibilityGrid

/-! Counts and norm weights on the first column of the integral four-column
box, with a single model and constants chosen before the widths. -/

public noncomputable section
open NumberField Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem sectionCubic_firstColumnData (K : Type) [Field K] [NumberField K] (n : ℕ)
    {α η : ℝ} (hα : 0 < α) (small : α < 1/3) (hη : 0 < η) :
    ∃ A ≥ (1:ℝ), ∀ F : Poly K (n+1), F.IsHomogeneous 3 → F ≠ 0 → ∃ (s : Kˣ) (Q : Poly (𝓞 K) (n+1)),
      MvPolynomial.map (algebraMap (𝓞 K) K) Q = (s:K) • F ∧ Q.IsHomogeneous 3 ∧
      sectionGridContent Q ≠ ⊥ ∧ ((sectionGridContent Q).absNorm:ℝ) ≤ A ∧
      ∀ (J : ℝ), 1 ≤ J → ∀ X : Finset (Vec (𝓞 K) (n+1)), (∀ x ∈ X, ∀ i, integralWidth (x i:K) J) →
        let T := coeffHeight F * J^3
        let v (x : Vec (𝓞 K) (n+1)) : ℝ := (Ideal.span {eval x Q}).absNorm
        (∀ x ∈ X, v x ≤ A*T) ∧ (X.card:ℝ) ≤ A*J^(n+1) ∧
        (((X.filter (fun x ↦ eval x Q = 0)).card:ℝ) ≤ A*J^n) ∧
        (∑ x ∈ X with eval x Q ≠ 0, (v x)^(-α)) ≤ A*T^η*J^n*(1+J*T^(-α)) := by
  classical
  obtain ⟨c, hc, d, hd, model⟩ := sectionCubic_firstColumnIntegralModel K n α η hα small hη
  let r := finrank ℚ K
  let a := (((n+1+2).choose 3:ℝ)^r)*c
  let b := ((3:ℝ)^r)^(n+1)
  let g := ((n+1:ℕ):ℝ)*3*b
  let A := max (max c d) (max a (max b g))
  have cA : c ≤ A := (le_max_left c d).trans (le_max_left ..)
  have bA : b ≤ A := ((le_max_left b g).trans (le_max_right ..)).trans (le_max_right ..)
  have gA : g ≤ A := ((le_max_right b g).trans (le_max_right ..)).trans (le_max_right ..)
  refine ⟨A, hc.trans cA, ?_⟩
  intro F hom nf
  obtain ⟨s, Q, eq, hQ, coeff, nQ, norm, moment⟩ := model F hom nf
  refine ⟨s, Q, eq, hQ, nQ, norm.trans ((le_max_right ..).trans (le_max_left ..)), ?_⟩
  intro J hJ X box T v
  let rK := algebraMap (𝓞 K) K
  let emb : Vec (𝓞 K) (n+1) ↪ Vec K (n+1) :=
    ⟨fun x ↦ rK ∘ x, fun x y eq ↦ funext fun i ↦ RingOfIntegers.coe_injective (congrFun eq i)⟩
  have value (x) : rK (eval x Q) = eval (emb x) ((s:K) • F) := by rw [MvPolynomial.map_eval, eq]; rfl
  have zero (x) : eval x Q = 0 ↔ eval (emb x) F = 0 := by
    rw [← (map_eq_zero_iff rK RingOfIntegers.coe_injective), value, smul_eq_C_mul, map_mul, eval_C]
    simp [s.ne_zero]
  have inside (x) (hx : x ∈ X) : emb x ∈ integralBox K (n+1) J :=
    ⟨fun i ↦ (box x hx i).1, fun i ↦ (box x hx i).2⟩
  have rect (x) (hx : x ∈ X) : emb x ∈ rectBox (fun _ ↦ J) := box x hx
  have hp : ((s:K) • F).IsHomogeneous 3 := by simpa only [smul_eq_C_mul] using hom.C_mul (s:K)
  have posJ := zero_lt_one.trans_le hJ
  have ht : 0 < T := mul_pos (Height.mulHeight_pos _) (pow_pos posJ 3)
  have normBound (x) (hx : x ∈ X) : v x ≤ A*T := by
    have size := cubicValue_relativeWidth hp (mul_nonneg (zero_le_one.trans hc) (Height.mulHeight_pos _).le)
      posJ.le coeff (inside x hx)
    rw [← value] at size
    have val := norm_le_relativeWidth (by positivity) (eval x Q) size
    calc v x ≤ _ := val
         _ = a*T := by dsimp only [a,T,r,coeffHeight]; ring
         _ ≤ A*T := mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) ht.le
  obtain ⟨full, cut⟩ := rectangularIntegralGrid K (fun _ : Fin (n+1) ↦ J) (fun _ ↦ hJ)
  have card : (X.card:ℝ) ≤ b*J^(n+1) := by
    have cnt := Set.ncard_le_ncard_of_injOn emb rect emb.injective.injOn full.1
    simpa only [Set.ncard_coe_finset, Fin.prod_const, b, r] using (Nat.cast_le.mpr cnt).trans full.2
  let Z := X.filter (fun x ↦ eval x Q = 0)
  let Y := X.filter (fun x ↦ eval x Q ≠ 0)
  have zeroSize : (Z.card:ℝ) ≤ g*J^n := by
    have bound := cut F 3 J nf hom.totalDegree_le posJ (fun _ ↦ le_rfl)
    have sub (x) (hx : x ∈ Z) := Finset.mem_filter.mp hx
    have cnt := Set.ncard_le_ncard_of_injOn (t := {y ∈ rectBox (fun _ ↦ J) | eval y F = 0}) emb (fun x (hx : x ∈ Z) ↦
      ⟨rect x (sub x hx).1, (zero x).mp (sub x hx).2⟩) emb.injective.injOn bound.1
    have raw := (Nat.cast_le.mpr cnt).trans bound.2
    simpa only [Set.ncard_coe_finset, Fin.prod_const, Nat.cast_ofNat, pow_succ J n, g, b, r,
      ← mul_assoc, mul_div_cancel_right₀ _ posJ.ne'] using raw
  refine ⟨normBound, card.trans (mul_le_mul_of_nonneg_right bA (pow_nonneg posJ.le _)),
    zeroSize.trans (mul_le_mul_of_nonneg_right gA (pow_nonneg posJ.le _)), ?_⟩
  have members (z) (hz : z ∈ Y.map emb) : z ∈ integralBox K (n+1) J ∧ eval z F ≠ 0 := by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨hx, nz⟩ := Finset.mem_filter.mp hx
    exact ⟨inside x hx, mt (zero x).mpr nz⟩
  have total := moment J hJ (Y.map emb) members
  rw [Finset.sum_map] at total
  have same (x) : v x = (|Algebra.norm ℚ (eval (emb x) ((s:K) • F))|:ℝ) := by
    rw [← value]; simpa only [Rat.cast_abs] using absNorm_span_eq_abs_fieldNorm (eval x Q)
  calc
    _ ≤ c*T^η*J^n*(1+J*T^(-α)) := by simpa only [← same] using total
    _ ≤ _ := by gcongr

end DimensionGrowth
