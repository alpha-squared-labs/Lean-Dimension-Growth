/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.GaussSums.ScalarSums
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFiniteSums

/-! Additive Fourier inversion on the nonsingular affine conic
ma² = μρ(1−ρ) in the rank-one nonzero-output row. -/

@[expose] public noncomputable section
open scoped BigOperators
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k] [DecidableEq k]

/-- The radial line sum above one ratio, including either omitted endpoint. -/
def quadricConicFibreSum (ψ : AddChar k ℂ) (m μ A B C ρ : k) : ℂ :=
  ∑ a ∈ Finset.univ.filter (fun a : k ↦ a^2*m = μ*ρ*(1-ρ)), ψ (A*a+B*ρ+C)

private theorem linearOrthogonality (ψ : AddChar k ℂ) (hψ : ψ ≠ 1) (c : k) :
    ∑ x : k, ψ (c*x) = if c = 0 then (Fintype.card k : ℂ) else 0 := by
  simpa only [mul_comm c, Nat.cast_ite, Nat.cast_zero] using
    AddChar.sum_mulShift c (AddChar.IsPrimitive.of_ne_one hψ)

omit [DecidableEq k] in
private theorem completeSquare (ψ : AddChar k ℂ) (hchar : ringChar k ≠ 2)
    (c L : k) (hc : c ≠ 0) :
    ∑ x : k, ψ (c*x^2+L*x) = ψ (-(L^2/(4*c))) * ∑ x : k, ψ (c*x^2) := by
  have h2 := Ring.two_ne_zero hchar
  have h4 : (4:k) ≠ 0 := by rw [show (4:k)=2*2 by ring]; exact mul_ne_zero h2 h2
  calc
    _ = ψ (-(L^2/(4*c))) * ∑ x : k, ψ (c*(x+L/(2*c))^2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [← AddChar.map_add_eq_mul]
      congr 1
      field_simp [hc,h2,h4]
      ring
    _ = _ := congrArg _ (Equiv.sum_comp (Equiv.addRight (L/(2*c))) (fun x : k ↦ ψ (c*x^2)))

/-- Including the zero twist, the Fourier transform differs from its
constant term by one ordinary Kloosterman sum times a binary Gauss factor. -/
theorem quadricConic_fourier_identity (ψ : AddChar k ℂ) (hψ : ψ ≠ 1) (hchar : ringChar k ≠ 2)
    (m μ A B C : k) (hm : m ≠ 0) (hμ : μ ≠ 0) :
    let G := fun c : k ↦ ∑ x : k, ψ (c*x^2)
    let q : ℂ := Fintype.card k
    q * ((∑ ρ : k, quadricConicFibreSum ψ m μ A B C ρ) -
        (if A=0 ∧ B=0 then q*ψ C else 0)) =
      G m * G μ * ψ (C+B/2) * kloostermanSum ψ (-μ/4) (-(A^2/(4*m)+B^2/(4*μ))) := by
  intro G q
  let f (ρ a t : k) := ψ (A*a+B*ρ+C+t*(a^2*m-μ*ρ*(1-ρ)))
  let block (t : k) := ψ C * ((∑ ρ : k, ψ ((t*μ)*ρ^2+(B-t*μ)*ρ)) *
    ∑ a : k, ψ ((t*m)*a^2+A*a))
  let top := if A=0 ∧ B=0 then q*ψ C else 0
  let D := -(A^2/(4*m)+B^2/(4*μ))
  let factor := G m * G μ * ψ (C+B/2)
  have total : q*(∑ ρ : k, quadricConicFibreSum ψ m μ A B C ρ)=∑ t : k, block t := by
    calc
      _ = ∑ ρ : k, ∑ a : k, ∑ t : k, f ρ a t := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ρ _
        rw [quadricConicFibreSum,Finset.sum_filter,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        have inserted : (∑ t : k, f ρ a t) =
            ψ (A*a+B*ρ+C) * ∑ t : k, ψ ((a^2*m-μ*ρ*(1-ρ))*t) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun t _ ↦ by simp only [f,mul_comm t,AddChar.map_add_eq_mul]
        rw [inserted,linearOrthogonality ψ hψ]
        simp only [sub_eq_zero]
        split_ifs <;> simp [q,mul_comm]
      _ = ∑ ρ : k, ∑ t : k, ∑ a : k, f ρ a t := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ t : k, ∑ ρ : k, ∑ a : k, f ρ a t := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro t _
        rw [Finset.sum_comm]
        dsimp only [block]
        simp only [Finset.sum_mul,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ρ _
        apply Finset.sum_congr rfl
        intro a _
        simp only [f,←AddChar.map_add_eq_mul]
        congr 1
        ring
  have base : block 0 = q*top := by
    by_cases hA : A=0
    · by_cases hB : B=0
      · simp [block,top,q,hA,hB]
        ring
      · simp [block,top,q,hA,hB,linearOrthogonality ψ hψ]
    · simp [block,top,q,hA,linearOrthogonality ψ hψ]
  have h2 := Ring.two_ne_zero hchar
  have h4 : (4:k) ≠ 0 := by rw [show (4:k)=2*2 by ring]; exact mul_ne_zero h2 h2
  have nonzero (t : k) (ht : t ≠ 0) : block t = factor * ψ ((-μ/4)*t+D/t) := by
    have gauss := (binaryGaussProduct ψ hψ hchar hm hμ).1 t ht
    change G (t*m) * G (t*μ) = G m * G μ at gauss
    have constant :
        C + -((B-t*μ)^2/(4*(t*μ))) + -(A^2/(4*(t*m))) = (C+B/2)+((-μ/4)*t+D/t) := by
      dsimp only [D]
      field_simp [ht,hm,hμ,h2,h4]
      ring
    calc
      block t = ψ (C + -((B-t*μ)^2/(4*(t*μ))) + -(A^2/(4*(t*m)))) * (G (t*m)*G (t*μ)) := by
        dsimp only [block]
        rw [completeSquare ψ hchar _ _ (mul_ne_zero ht hμ), completeSquare ψ hchar _ _ (mul_ne_zero ht hm)]
        simp only [AddChar.map_add_eq_mul,G]
        ring
      _ = _ := by rw [gauss,constant,AddChar.map_add_eq_mul]; dsimp only [factor]; ring
  have atAll (t : k) : block t =
      (if t=0 then q*top else 0) + factor*(if t=0 then 0 else ψ ((-μ/4)*t+D/t)) := by
    by_cases ht : t=0
    · simpa only [ht,ite_true,mul_zero,add_zero] using base
    · simpa only [ite_eq_right ht,zero_add] using nonzero t ht
  simp_rw [atAll] at total
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at total
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] at total
  change q*((∑ ρ : k, quadricConicFibreSum ψ m μ A B C ρ)-top) =
    factor*(∑ t : k, if t=0 then 0 else ψ ((-μ/4)*t+D/t))
  linear_combination total

/-- For every frequency pair, removal of its constant term leaves a
complete-conic Fourier coefficient of size at most 2√q. -/
theorem quadricConic_complete_bound (ψ : AddChar k ℂ) (hψ : ψ ≠ 1) (hchar : ringChar k ≠ 2)
    (hK : ∀ z : k, z ≠ 0 → ‖kloostermanSum ψ 1 z‖ ≤ 2*Real.sqrt (residueSize k))
    (m μ A B C : k) (hm : m ≠ 0) (hμ : μ ≠ 0) :
    ‖(∑ ρ : k, quadricConicFibreSum ψ m μ A B C ρ) -
      (if A=0 ∧ B=0 then (Fintype.card k:ℂ)*ψ C else 0)‖ ≤ 2*Real.sqrt (residueSize k) := by
  let a := -μ/4
  let d := -(A^2/(4*m)+B^2/(4*μ))
  have h2 := Ring.two_ne_zero hchar
  have h4 : (4:k) ≠ 0 := by rw [show (4:k)=2*2 by ring]; exact mul_ne_zero h2 h2
  have ha : a ≠ 0 := div_ne_zero (neg_ne_zero.mpr hμ) h4
  have kl : ‖kloostermanSum ψ a d‖ ≤ 2*Real.sqrt (residueSize k) := by
    simpa only [kloostermanSum,pow_zero,one_mul] using
      (scalarSums_of_kloosterman ψ hψ hchar hK a d 0).1 (Or.inl ha)
  have gauss := (binaryGaussProduct ψ hψ hchar hm hμ).2
  have eq := congrArg norm (quadricConic_fourier_identity ψ hψ hchar m μ A B C hm hμ)
  rw [norm_mul,norm_mul,norm_mul,gauss,AddChar.norm_apply,mul_one,Complex.norm_natCast] at eq
  exact le_of_mul_le_mul_left (eq.trans_le (mul_le_mul_of_nonneg_left kl (by unfold residueSize; positivity)))
    (Nat.cast_pos.mpr Fintype.card_pos)

/-- Each deleted ratio contributes just its point a=0. -/
theorem quadricConic_remove_endpoints (ψ : AddChar k ℂ) (m μ A B C : k) (hm : m ≠ 0) :
    (∑ ρ ∈ quadricZeroCentreRatios k, quadricConicFibreSum ψ m μ A B C ρ) + ψ C + ψ (B+C) =
      ∑ ρ : k, quadricConicFibreSum ψ m μ A B C ρ := by
  let S := quadricConicFibreSum ψ m μ A B C
  have zero : S 0 = ψ C := by simp [S,quadricConicFibreSum,Finset.sum_filter,hm]
  have one : S 1 = ψ (B+C) := by simp [S,quadricConicFibreSum,Finset.sum_filter,hm]
  have part : quadricZeroCentreRatios k = ((Finset.univ : Finset k).erase 0).erase 1 := by
    ext ρ
    simp [quadricZeroCentreRatios,and_comm]
  have cut₀ := Finset.univ.sum_erase_add S (Finset.mem_univ 0)
  have cut₁ := ((Finset.univ : Finset k).erase 0).sum_erase_add S (show (1:k) ∈ _ from by simp)
  change (∑ ρ ∈ quadricZeroCentreRatios k, S ρ)+ψ C+ψ (B+C)= ∑ ρ : k, S ρ
  rw [part,← zero,← one]
  linear_combination cut₀ + cut₁

/-- On the true ratio set the same main term has error at most 2√q+2. -/
theorem quadricConic_punctured_bound (ψ : AddChar k ℂ) (hψ : ψ ≠ 1) (hchar : ringChar k ≠ 2)
    (hK : ∀ z : k, z ≠ 0 → ‖kloostermanSum ψ 1 z‖ ≤ 2*Real.sqrt (residueSize k))
    (m μ A B C : k) (hm : m ≠ 0) (hμ : μ ≠ 0) :
    ‖(∑ ρ ∈ quadricZeroCentreRatios k, quadricConicFibreSum ψ m μ A B C ρ) -
      (if A=0 ∧ B=0 then (Fintype.card k:ℂ)*ψ C else 0)‖ ≤ 2*Real.sqrt (residueSize k)+2 := by
  let top := if A=0 ∧ B=0 then (Fintype.card k:ℂ)*ψ C else 0
  let full := ∑ ρ : k, quadricConicFibreSum ψ m μ A B C ρ
  let cut := ∑ ρ ∈ quadricZeroCentreRatios k, quadricConicFibreSum ψ m μ A B C ρ
  have remove : cut+ψ C+ψ (B+C)=full := quadricConic_remove_endpoints ψ m μ A B C hm
  change ‖cut-top‖ ≤ _
  rw [show cut-top=(full-top)-(ψ C+ψ (B+C)) from by rw [←remove]; abel]
  apply (norm_sub_le ..).trans
  exact add_le_add (quadricConic_complete_bound ψ hψ hchar hK m μ A B C hm hμ)
    ((norm_add_le ..).trans (by simp; norm_num))

end DimensionGrowth
