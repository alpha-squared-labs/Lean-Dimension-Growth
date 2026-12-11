/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.IntegralSections.SectionCongruenceBoxes
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.CubicPolarWidths
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum

/-! A prime divisor of the section content may be larger than a column
width. In that case the prime-power density alone does not count the box
lifts. Use the unit coordinate of the bounded direction on the original box. -/

public noncomputable section
open NumberField MvPolynomial Module
namespace DimensionGrowth

private theorem integerRingWidth_card {K : Type} [Field K] [NumberField K]
    {L : ℝ} (hL : 1 ≤ L) :
    CardBound {t : 𝓞 K | integralWidth (t:K) L} (3^finrank ℚ K * L) := by
  simpa [max_eq_right hL] using idealCosetWidth_card (⊤ : Ideal (𝓞 K)) top_ne_bot 0 L (zero_le_one.trans hL)

private theorem cubicPrime_unitDirectionBox {K : Type} [Field K] [NumberField K] {n : ℕ}
    (Q : Poly (𝓞 K) (n+1)) (hom : Q.IsHomogeneous 3) (p : Ideal (𝓞 K)) [p.IsPrime]
    (np : p ≠ ⊥) (u : Vec (𝓞 K) (n+1)) (last : u (Fin.last n) = 1)
    (bounded : ∀ i, HouseBound (u i:K) 3) (unit : eval u Q ∉ p) {L : ℝ} (hL : 1 ≤ L) :
    let c := (3:ℝ)^finrank ℚ K
    CardBound (sectionCongruenceColumn Q p L)
      ((c*4^finrank ℚ K)^n * (3*c) * L^n * max 1 (L/p.absNorm)) := by
  classical
  intro c
  let r := finrank ℚ K
  let T := 4^r*L
  let Y := {b : Vec (𝓞 K) n | ∀ i, integralWidth (b i:K) T}
  have hT : 1 ≤ T := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hL
  have params : CardBound Y ((c*T)^n) := by
    simpa only [Y, c, Set.mem_ofPred_eq, Fin.prod_const] using
      CardBound.pi (fun _ : Fin n ↦ integerRingWidth_card (K := K) hT)
  let key (x : Vec (𝓞 K) (n+1)) (i : Fin n) := x i.castSucc - x (Fin.last n)*u i.castSucc
  let line (b : Vec (𝓞 K) n) (t : 𝓞 K) := t • u + Fin.snoc b 0
  have recover (x : Vec (𝓞 K) (n+1)) : line (key x) (x (Fin.last n)) = x := by
    funext i
    cases i using Fin.lastCases <;> simp [line, last, key, Pi.smul_apply]
  have fits (x) (hx : x ∈ sectionCongruenceColumn Q p L) : key x ∈ Y := by
    let W := L^((r:ℝ)⁻¹)
    have w (i) : HouseBound (x i:K) W := houseBound_of_relativeWidth (zero_le_one.trans hL) (hx.1 i)
    intro i
    have size := ((w i.castSucc).sub ((w (Fin.last n)).mul (bounded i.castSucc))).relativeWidth
    change integralWidth ((x i.castSucc:K)-(x (Fin.last n):K)*(u i.castSucc:K)) ((W+W*3)^r) at size
    rwa [show W+W*3 = 4*W by ring, mul_pow,
      show W^r = L from Real.rpow_inv_natCast_pow (zero_le_one.trans hL) finrank_pos.ne'] at size
  let S (b : Y) := {t : 𝓞 K | integralWidth (t:K) L ∧ eval (line b.val t) Q ∈ p}
  have fibre (b : Y) : CardBound (S b) (3*c*max 1 (L/p.absNorm)) := by
    obtain ⟨g, upper, coeff, value⟩ := sectionCubic_parallelLine hom u (Fin.snoc b.val 0)
    have ne : eval u Q ≠ 0 := fun h ↦ unit (h ▸ p.zero_mem)
    have deg : g.natDegree = 3 := upper.antisymm (Polynomial.le_natDegree_of_ne_zero (coeff ▸ ne))
    have lc : g.leadingCoeff = eval u Q := by rwa [Polynomial.leadingCoeff, deg]
    have cnt := primePower_polynomial_box K p np g (a := 0) (k := 1) (e := 1)
      (by simpa only [lc, zero_add, pow_one] using unit) (by decide) (by simp) L (zero_le_one.trans hL)
    simpa only [pow_one, value, S, line, deg, Nat.cast_ofNat, mul_assoc] using cnt
  have each (b : Y) : CardBound (line b.val '' S b) (3*c*max 1 (L/p.absNorm)) :=
    ⟨(fibre b).1.image _, (Nat.cast_le.mpr (Set.ncard_image_le (fibre b).1)).trans (fibre b).2⟩
  have cover (x) (hx : x ∈ sectionCongruenceColumn Q p L) : ∃ b : Y, x ∈ line b.val '' S b := by
    refine ⟨⟨key x, fits x hx⟩, x (Fin.last n), ⟨hx.1 _, ?_⟩, recover x⟩
    simpa only [recover] using hx.2
  apply (cardBound_of_set_cover params _ _ cover (by dsimp only [c]; positivity) each).weaken
  dsimp only [T]
  rw [← mul_assoc c, mul_pow]
  exact le_of_eq (by ring)

/-- At a prime p, any width L ≥ 1 is allowed, including L < Np.
Primes dividing the grid content cost at most one factor of its norm. -/
theorem sectionCubic_primeColumnBox (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ Q : Poly (𝓞 K) (n+1), Q.IsHomogeneous 3 → sectionGridContent Q ≠ ⊥ →
      ∀ p : Ideal (𝓞 K), p.IsPrime → p ≠ ⊥ → ∀ L : ℝ, 1 ≤ L →
      CardBound (sectionCongruenceColumn Q p L)
        (C*(sectionGridContent Q).absNorm*L^n*max 1 (L/p.absNorm)) := by
  classical
  let r := finrank ℚ K
  let c := (3:ℝ)^r
  let G := (c*4^r)^n*(3*c)
  let C := max (max 1 G) (c^(n+1))
  have hC : 1 ≤ C := (le_max_left 1 G).trans (le_max_left ..)
  refine ⟨C, hC, ?_⟩
  intro Q hom nz p prime np L hL
  let : p.IsPrime := prime
  let N : ℝ := (sectionGridContent Q).absNorm
  have hN : 1 ≤ N := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp nz))
  have qpos : 0 < (p.absNorm:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp np))
  by_cases bad : sectionGridContent Q ≤ p
  · have norm : (p.absNorm:ℝ) ≤ N := by
      dsimp only [N]
      exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp nz))
        (Ideal.absNorm_dvd_absNorm_of_le bad)
    have width : L ≤ N*max 1 (L/p.absNorm) := calc
      L = p.absNorm*(L/(p.absNorm:ℝ)) := by field_simp
      _ ≤ _ := mul_le_mul norm (le_max_right ..) (div_nonneg (zero_le_one.trans hL) qpos.le) (zero_le_one.trans hN)
    have total := CardBound.pi (fun _ : Fin (n+1) ↦ integerRingWidth_card (K := K) hL)
    apply (total.subset (fun x (h : x ∈ sectionCongruenceColumn Q p L) ↦ h.1)).weaken
    calc
      _ = (c^(n+1)*L^n)*L := by rw [Fin.prod_const, mul_pow, pow_succ L n]; ring
      _ ≤ (C*L^n)*(N*max 1 (L/p.absNorm)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)) width (zero_le_one.trans hL)
          (mul_nonneg (zero_le_one.trans hC) (by positivity))
      _ = _ := by change _ = C*N*L^n*max 1 (L/p.absNorm); ring
  · obtain ⟨v, unit⟩ : ∃ v : Fin n → Fin 4, eval (affineChartGridPoint (𝓞 K) v) Q ∉ p := by
      by_contra! h
      exact bad (Ideal.span_le.mpr (Set.range_subset_iff.mpr h))
    let u := affineChartGridPoint (𝓞 K) v
    have bounded (i) : HouseBound (u i:K) 3 := by
      cases i using Fin.lastCases with
      | last => simpa [u, affineChartGridPoint] using (HouseBound.natCast (K := K) 1).mono (S := 3) (by norm_num)
      | cast j =>
        simpa [u, affineChartGridPoint] using
          (HouseBound.natCast (K := K) (v j).val).mono (S := 3) (by exact_mod_cast Nat.le_of_lt_succ (v j).isLt)
    apply (cubicPrime_unitDirectionBox Q hom p np u (Fin.snoc_last ..) bounded unit hL).weaken
    have scale : G ≤ C*N := ((le_max_right 1 G).trans (le_max_left ..)).trans
      (le_mul_of_one_le_right (zero_le_one.trans hC) hN)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right scale (by positivity)) (zero_le_one.trans (le_max_left ..))

end DimensionGrowth
