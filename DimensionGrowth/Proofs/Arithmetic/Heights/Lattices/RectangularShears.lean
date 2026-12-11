/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.GoodReduction.RectangularModuli
public import DimensionGrowth.Proofs.Arithmetic.GoodReduction.RectangularResidues

/-! Finite choices of a homogeneous shear compress one relative side of
the box while keeping a nonzero pivot of relative width R fixed. -/

public noncomputable section
open Module NumberField
namespace DimensionGrowth

/-- Both field constants and the prime list length precede the box and
its points. There are O(B^θ T/R) possible pairs (q,b) for one side. -/
theorem rectangularShearChoices (K : Type) [Field K] [NumberField K] (A θ : ℝ) (hθ : 0 < θ) :
    ∃ M ≥ (1:ℝ), ∃ D ≥ (1:ℝ), ∀ B R T : ℝ, 2 ≤ B → 1 ≤ R → R ≤ T → R ≤ B^A →
      ∃ V : Finset (ℕ × K), (V.card:ℝ) ≤ M*B^θ*(T/R) ∧ (∀ a ∈ V, a.1 ≠ 0) ∧
        ∀ x z : K, integralWidth x T → integralWidth z R → z ≠ 0 →
          ∃ a ∈ V, integralWidth ((x-a.2*z)/a.1) (D*R) := by
  classical
  let r := finrank ℚ K
  have hr : 0 < (r:ℝ) := by exact_mod_cast (finrank_pos : 0 < finrank ℚ K)
  let γ := θ*(r:ℝ)⁻¹
  obtain ⟨L,C,hC,primes⟩ := rectangularPrimeList A γ (mul_pos hθ (inv_pos.mpr hr))
  obtain ⟨H,hH,lifts⟩ := boundedRationalModulusResidues K
  let M := max 1 ((L:ℝ)*3^r*(H*C)^r)
  refine ⟨M,le_max_left ..,(1+H)^r,one_le_pow₀ (by linarith),?_⟩
  intro B R T hb hR hT allowed
  have pb : 0 < B := by linarith
  have pr := zero_lt_one.trans_le hR
  have side : 1 ≤ T/R := (one_le_div pr).mpr hT
  have loss : 1 ≤ B^θ := Real.one_le_rpow (by linarith) hθ.le
  let X := (B^θ*(T/R))^((r:ℝ)⁻¹)
  have lo : B^γ ≤ X := by
    rw [show γ = θ*(r:ℝ)⁻¹ from rfl, Real.rpow_mul pb.le]
    exact Real.rpow_le_rpow (Real.rpow_nonneg pb.le _) (le_mul_of_one_le_right (Real.rpow_nonneg pb.le _) side)
      (inv_nonneg.mpr hr.le)
  have one : 1 ≤ X := Real.one_le_rpow (one_le_mul_of_one_le_of_one_le loss side) (inv_nonneg.mpr hr.le)
  have power : X^r = B^θ*(T/R) := Real.rpow_inv_natCast_pow (by positivity) (Nat.ne_zero_of_lt finrank_pos)
  obtain ⟨p, bounds, avoids⟩ := primes B X hb lo
  let P := Finset.univ.image p
  have base : 1 ≤ H*C*X := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hH hC) one
  have scalars := integralWidth_card K ((H*C*X)^r) (one_le_pow₀ base)
  let S := scalars.1.toFinset
  refine ⟨P ×ˢ S, ?_, ?_, ?_⟩
  · have pc : P.card ≤ L := (Finset.card_image_le).trans_eq (by simp)
    have sc : (S.card:ℝ) ≤ 3^r*(H*C*X)^r := by
      simpa only [S,← Set.ncard_eq_toFinset_card] using scalars.2
    rw [Finset.card_product, Nat.cast_mul]
    calc
      _ ≤ (L:ℝ)*(3^r*(H*C*X)^r) := mul_le_mul (Nat.cast_le.mpr pc) sc (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      _ = ((L:ℝ)*3^r*(H*C)^r)*B^θ*(T/R) := by rw [mul_pow (H*C), power]; ring
      _ ≤ _ := by gcongr; exact le_max_right ..
  · rintro ⟨q,b⟩ mem
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_product.mp mem).1
    exact (bounds i).1.ne_zero
  · intro x z sx sz nz
    let a : 𝓞 K := ⟨x,sx.1⟩
    let u : 𝓞 K := ⟨z,sz.1⟩
    let N := (Ideal.span {u}).absNorm
    have pn : N ≠ 0 := by
      intro eq
      have zero := Ideal.span_singleton_eq_bot.mp (Ideal.absNorm_eq_zero_iff.mp eq)
      exact nz (congrArg (algebraMap (𝓞 K) K) zero)
    obtain ⟨i, avoid⟩ := avoids N pn ((norm_le_relativeWidth pr.le u sz).trans allowed)
    obtain ⟨b, div, bound⟩ := boundedPivotResidue (x := a) (z := u)
      (lifts (p i) (bounds i).1.ne_zero) ((bounds i).1.coprime_iff_not_dvd.mpr avoid)
    have arch : ∀ v : InfinitePlace K, v (b:K) ≤ H*C*X := fun v ↦ (bound v).trans
      ((mul_le_mul_of_nonneg_left (bounds i).2.2 (zero_le_one.trans hH)).trans_eq (mul_assoc H C X).symm)
    have member : (b:K) ∈ S := scalars.1.mem_toFinset.mpr
      ⟨b.property, fun v ↦ pow_le_pow_left₀ (apply_nonneg ..) (arch v) _⟩
    have scale : T/R ≤ (p i:ℝ)^r := (le_mul_of_one_le_left (zero_le_one.trans side) loss).trans
      (power.symm.le.trans (pow_le_pow_left₀ (zero_le_one.trans one) (bounds i).2.1 _))
    exact ⟨(p i,(b:K)), Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),member⟩,
      rationalShear_width (bounds i).1.pos div pr (zero_le_one.trans hH) sx sz bound ((div_le_iff₀ pr).mp scale)⟩

/-- Perform all the coordinate shears at once. The pivot is unchanged. -/
@[expose] def rectangularShearEquiv {K : Type} [Field K] {m : ℕ} (j : Fin m)
    (q b : Vec K m) (nz : ∀ i, q i ≠ 0) : Vec K m ≃ₗ[K] Vec K m where
  toFun x i := if i = j then x j else (x i-b i*x j)/q i
  invFun y i := if i = j then y j else q i*y i+b i*y j
  left_inv x := by
    funext i
    by_cases h : i = j <;> simp [h, nz, mul_div_cancel₀]
  right_inv y := by
    funext i
    by_cases h : i = j <;> simp [h, nz, mul_div_cancel_left₀]
  map_add' x y := by
    funext i
    by_cases h : i = j <;> simp [h, Pi.add_apply]
    ring
  map_smul' a x := by
    funext i
    by_cases h : i = j <;> simp [h, Pi.smul_apply]
    ring

theorem rectangularShearEquiv_apply {K : Type} [Field K] {m : ℕ} (j : Fin m)
    (q b : Vec K m) (nz : ∀ i, q i ≠ 0) (x : Vec K m) (i : Fin m) :
    rectangularShearEquiv j q b nz x i = if i = j then x j else (x i-b i*x j)/q i := rfl

end DimensionGrowth
