/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFiniteSums
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Polynomial.Roots

/-! The two-variable character sum on a common zero line in the quadric-span count in effective
rank at least ten. The ratio coefficient has at most two preimages and the cube map at most three.
Additive orthogonality supplies the half-power saving. -/

public noncomputable section
open scoped ComplexConjugate
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k]

open scoped Classical in
private theorem zeroLine_ratio_fibre (a t : k) (unit : a ≠ 0) :
    ((quadricZeroCentreRatios k).filter (fun ρ : k ↦ a/(ρ*(1-ρ))=t)).card ≤ 2 := by
  classical
  let V := (quadricZeroCentreRatios k).filter (fun ρ : k ↦ a/(ρ*(1-ρ))=t)
  change V.card ≤ 2
  rcases V.eq_empty_or_nonempty with empty | ⟨s,hs⟩
  · simp [empty]
  have coeff (r : k) (hr : r ∈ V) : t*(r*(1-r))=a := by
    obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hr
    obtain ⟨n0,n1⟩ := (Finset.mem_filter.mp mem).2
    exact ((div_eq_iff (mul_ne_zero n0 (sub_ne_zero.mpr n1.symm))).mp eq).symm
  have nt : t ≠ 0 := fun e ↦ unit (by simpa [e] using (coeff s hs).symm)
  have sub : V ⊆ {s,1-s} := by
    intro r hr
    have h := mul_left_cancel₀ nt ((coeff r hr).trans (coeff s hs).symm)
    have diff : (r-s)*(r-(1-s))=0 := by linear_combination -h
    simpa using (mul_eq_zero.mp diff).imp sub_eq_zero.mp sub_eq_zero.mp
  exact (Finset.card_le_card sub).trans (Finset.card_insert_le .. |>.trans (by simp))

open scoped Classical in
private theorem zeroLine_cube_fibre (s : k) :
    (Finset.univ.filter (fun x : k ↦ x^3=s)).card ≤ 3 := by
  classical
  have eq : Finset.univ.filter (fun x : k ↦ x^3=s) = (Polynomial.nthRoots 3 s).toFinset := by
    ext x
    simp [Polynomial.mem_nthRoots (by decide : 0 < 3)]
  rw [eq]
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 3 s)

private theorem zeroLine_frequency_energy (ψ : AddChar k ℂ) (nontriv : ψ ≠ 1) (A : k) :
    ∑ t : k, ‖∑ x : k, ψ (t*x^3+A*x)‖^2 ≤ 3*(Fintype.card k : ℝ)^2 := by
  classical
  let q : ℕ := Fintype.card k
  let E (t : k) := ∑ x : k, ψ (t*x^3+A*x)
  have expand (t : k) : (↑(‖E t‖^2):ℂ) =
      ∑ xy : k × k, ψ (A*(xy.1-xy.2))*ψ (t*(xy.1^3-xy.2^3)) := by
    rw [←Complex.normSq_eq_norm_sq,←Complex.mul_conj,Fintype.sum_prod_type]
    simp only [E,map_sum,Finset.sum_mul,Finset.mul_sum,
      AddChar.starComp_apply (CharP.char_is_prime k (ringChar k)).pos,AddChar.inv_apply]
    conv_lhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    rw [←ψ.map_add_eq_mul,←ψ.map_add_eq_mul]
    congr 1
    ring
  have orth (s : k) : ∑ t : k, ψ (t*s) = if s=0 then (q:ℂ) else 0 := by
    simpa only [q,Nat.cast_ite,Nat.cast_zero] using AddChar.sum_mulShift s (AddChar.IsPrimitive.of_ne_one nontriv)
  have en : (↑(∑ t : k, ‖E t‖^2):ℂ) =
      ∑ x : k, ∑ y ∈ Finset.univ.filter (fun y : k ↦ y^3=x^3), ψ (A*(x-y))*(q:ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [expand]
    rw [Finset.sum_comm]
    simp_rw [←Finset.mul_sum,orth]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro y _
    by_cases h : y^3=x^3
    · simp [h]
    · simp [h,sub_ne_zero.mpr (Ne.symm h)]
  have enReal := congrArg norm en
  rw [Complex.norm_real,Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))] at enReal
  change ∑ t : k, ‖E t‖^2 ≤ _
  rw [enReal]
  calc
    _ ≤ ∑ x : k, ∑ y ∈ Finset.univ.filter (fun y : k ↦ y^3=x^3), ‖ψ (A*(x-y))*(q:ℂ)‖ :=
      (norm_sum_le ..).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le ..)
    _ ≤ ∑ _x : k, 3*(q:ℝ) := by
      apply Finset.sum_le_sum
      intro x _
      simp only [norm_mul,AddChar.norm_apply,one_mul,Complex.norm_natCast,Finset.sum_const,nsmul_eq_mul]
      gcongr
      exact_mod_cast zeroLine_cube_fibre (x^3)
    _ = _ := by simp [q]; ring

/-- At a nonzero cubic coefficient the joint ratio and line sum has
squared norm at most 6 q³, for every pair of normal twists. -/
theorem quadricZeroLine_cubic_bound (ψ : AddChar k ℂ) (nontriv : ψ ≠ 1) (a A B C : k) (unit : a ≠ 0) :
    ‖∑ ρ ∈ quadricZeroCentreRatios k, ∑ x : k,
      ψ ((a/(ρ*(1-ρ)))*x^3+A*x+B*ρ+C)‖^2 ≤ 6*(Fintype.card k:ℝ)^3 := by
  classical
  let V := quadricZeroCentreRatios k
  let f (ρ : k) := a/(ρ*(1-ρ))
  let E (t : k) := ∑ x : k, ψ (t*x^3+A*x)
  have split (ρ : k) : (∑ x : k, ψ (f ρ*x^3+A*x+B*ρ+C))=E (f ρ)*ψ (B*ρ+C) := by
    simp only [E,←add_assoc,Finset.sum_mul,←ψ.map_add_eq_mul]
  have normBound : ‖∑ ρ ∈ V, ∑ x : k, ψ (f ρ*x^3+A*x+B*ρ+C)‖ ≤ ∑ ρ ∈ V, ‖E (f ρ)‖ := by
    simp_rw [split]
    simpa only [norm_mul,AddChar.norm_apply,mul_one] using
      (norm_sum_le V (fun ρ ↦ E (f ρ)*ψ (B*ρ+C)))
  have grouped : (∑ ρ ∈ V, ‖E (f ρ)‖^2) ≤ 2*∑ t : k, ‖E t‖^2 := by
    rw [←Finset.sum_fiberwise' V f (fun t ↦ ‖E t‖^2),Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t _
    simp only [Finset.sum_const,nsmul_eq_mul]
    gcongr
    exact_mod_cast zeroLine_ratio_fibre a t unit
  calc
    _ ≤ (∑ ρ ∈ V, ‖E (f ρ)‖)^2 := pow_le_pow_left₀ (norm_nonneg _) normBound 2
    _ ≤ (V.card:ℝ)*∑ ρ ∈ V, ‖E (f ρ)‖^2 := sq_sum_le_card_mul_sum_sq
    _ ≤ (Fintype.card k:ℝ)*(2*(3*(Fintype.card k:ℝ)^2)) := by
      gcongr
      · exact_mod_cast Finset.card_le_univ V
      · exact grouped.trans (mul_le_mul_of_nonneg_left (zeroLine_frequency_energy ψ nontriv A) (by norm_num))
    _ = _ := by ring

open scoped Classical in
/-- At zero cubic coefficient both variables have linear phases. The
two omitted ratio endpoints are retained in the exact formula. -/
theorem quadricZeroLine_linear_sum (ψ : AddChar k ℂ) (nontriv : ψ ≠ 1) (A B C : k) :
    (∑ ρ ∈ quadricZeroCentreRatios k, ∑ x : k, ψ (A*x+B*ρ+C)) =
      (if A=0 then (Fintype.card k:ℂ) else 0)*ψ C*
        ((if B=0 then (Fintype.card k:ℂ) else 0)-1-ψ B) := by
  classical
  let q : ℕ := Fintype.card k
  have full (s : k) : ∑ x : k, ψ (s*x) = if s=0 then (q:ℂ) else 0 := by
    simpa only [q,mul_comm s,Nat.cast_ite,Nat.cast_zero] using
      (AddChar.sum_mulShift s (AddChar.IsPrimitive.of_ne_one nontriv))
  have rat : quadricZeroCentreRatios k=((Finset.univ : Finset k).erase 0).erase 1 := by
    ext x
    simp [quadricZeroCentreRatios,and_comm]
  have punct : (∑ ρ ∈ quadricZeroCentreRatios k, ψ (B*ρ)) =
      (if B=0 then (q:ℂ) else 0)-1-ψ B := by
    rw [rat]
    have h0 := (Finset.univ.sum_erase_add (fun r : k ↦ ψ (B*r)) (Finset.mem_univ 0)).trans (full B)
    have h1 := ((Finset.univ : Finset k).erase 0).sum_erase_add (fun r : k ↦ ψ (B*r))
      (show (1:k) ∈ (Finset.univ : Finset k).erase 0 by simp)
    simp only [mul_zero,AddChar.map_zero_eq_one,mul_one] at h0 h1
    linear_combination h0+h1
  simp_rw [ψ.map_add_eq_mul,←Finset.sum_mul,full]
  rw [←Finset.mul_sum,punct]
  ring

end DimensionGrowth
