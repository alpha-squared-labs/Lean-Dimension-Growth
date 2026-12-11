/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.GaussSums.CharacterSums
import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality

/-! Extension of an arbitrary lattice character on a small physical box by
characters of a single finite residue field. Convolving two boxes with room
between their boundaries gives a plateau. Its Fourier mass is uniformly
bounded by the box volume ratio, independently of the character. -/

public noncomputable section
open scoped Classical ComplexConjugate
namespace DimensionGrowth

variable {k Γ : Type*} [Field k] [Fintype k] [AddCommGroup Γ] {n : ℕ}

private theorem dotColumn_orthogonality (ψ : AddChar k ℂ) (nontriv : ψ≠1) (u v : Vec k n) :
    (∑ l, ψ (-dot l u)*ψ (dot l v)) = if u=v then (Fintype.card k:ℂ)^n else 0 := by
  have identity (l : Vec k n) : -dot l u+dot l v=dot (v-u) l := by
    simp only [dot, Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
    simp_rw [mul_comm (l _) _]
    abel
  simp_rw [←AddChar.map_add_eq_mul,identity,sum_char_dot ψ nontriv,sub_eq_zero]
  rcases eq_or_ne u v with rfl | h
  · rfl
  · simp [h,Ne.symm h]

private def boxSample (ψ : AddChar k ℂ) (ρ : Γ →+ Vec k n)
    (χ : Γ → ℂ) (U : Finset Γ) (l : Vec k n) : ℂ :=
  ∑ u ∈ U, χ u * ψ (-dot l (ρ u))

private theorem boxSample_inversion (ψ : AddChar k ℂ) (nontriv : ψ≠1) (ρ : Γ →+ Vec k n)
    (χ : Γ → ℂ) (U : Finset Γ) (inj : Set.InjOn ρ (U:Set Γ)) {x : Γ} (mem : x∈U) :
    (∑ l,boxSample ψ ρ χ U l*ψ (dot l (ρ x)))=χ x*(Fintype.card k:ℂ)^n := by
  simp only [boxSample,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [←Finset.mul_sum,dotColumn_orthogonality ψ nontriv]
  rw [Finset.sum_eq_single_of_mem x mem]
  · simp
  · intro y hy neq
    simp [show ρ y≠ρ x from fun eq ↦ neq (inj hy mem eq)]

private theorem boxSample_energy (ψ : AddChar k ℂ) (nontriv : ψ≠1) (ρ : Γ →+ Vec k n)
    (χ : Γ → ℂ) (unit : ∀ x,‖χ x‖=1) (U : Finset Γ) (inj : Set.InjOn ρ (U:Set Γ)) :
    ∑ l,‖boxSample ψ ρ χ U l‖^2=(Fintype.card k:ℝ)^n*U.card := by
  let N := (Fintype.card k:ℂ)^n
  have conjNeg (a : k) : conj (ψ (-a))=ψ a := by
    rw [←AddChar.inv_apply_eq_conj,AddChar.map_neg_eq_inv,inv_inv]
  have unfoldConj (l : Vec k n) :
      conj (boxSample ψ ρ χ U l)=∑ x ∈ U,conj (χ x)*ψ (dot l (ρ x)) := by
    simp only [boxSample,map_sum,map_mul,conjNeg]
  have inner (x : Γ) (hx : x∈U) :
      ∑ l,boxSample ψ ρ χ U l*(conj (χ x)*ψ (dot l (ρ x)))=N := by
    simp_rw [mul_left_comm (boxSample ψ ρ χ U _) (conj (χ x)),←Finset.mul_sum]
    rw [boxSample_inversion ψ nontriv ρ χ U inj hx,←mul_assoc,Complex.conj_mul',unit]
    simp [N]
  apply Complex.ofReal_injective
  push_cast
  simp_rw [←Complex.mul_conj',unfoldConj,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact (Finset.sum_congr rfl inner).trans (by simp [N,mul_comm])

/-- Let `ρ` be injective on each of the finite lattice sets `A,D`. On every
`x` such that `x-D ⊆ A`, an arbitrary unitary lattice character is exactly a
linear combination of finite-field characters. The same coefficients work
at every such point; their total norm is at most `(1+#A/#D)/2`. -/
theorem finiteBox_characterExtension (ψ : AddChar k ℂ) (nontriv : ψ≠1)
    (ρ : Γ →+ Vec k n) (χ : Γ → ℂ) (unit : ∀ x,‖χ x‖=1)
    (add : ∀ x y,χ (x+y)=χ x*χ y)
    (A D : Finset Γ) (Ainj : Set.InjOn ρ (A:Set Γ)) (Dinj : Set.InjOn ρ (D:Set Γ))
    (positive : D.Nonempty) :
    ∃ c : Vec k n → ℂ, (∑ l,‖c l‖)≤(1+(A.card:ℝ)/D.card)/2 ∧
      ∀ x : Γ, (∀ v∈D,x-v∈A) → ∑ l,c l*ψ (dot l (ρ x))=χ x := by
  let N := (Fintype.card k:ℝ)^n
  let FA := boxSample ψ ρ χ A
  let FD := boxSample ψ ρ χ D
  let c (l : Vec k n) := FA l*FD l / ((N*D.card:ℝ):ℂ)
  have np : 0<N := pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _
  have dp : 0<(D.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr positive)
  have denom : 0<N*D.card := mul_pos np dp
  refine ⟨c,?_,?_⟩
  · have each (l : Vec k n) : ‖FA l‖*‖FD l‖ ≤ (‖FA l‖^2+‖FD l‖^2)/2 := by
      nlinarith [sq_nonneg (‖FA l‖-‖FD l‖)]
    have ea := boxSample_energy ψ nontriv ρ χ unit A Ainj
    have ed := boxSample_energy ψ nontriv ρ χ unit D Dinj
    calc
      _ = (∑ l,‖FA l‖*‖FD l‖)/(N*D.card) := by
        simp only [c,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos np,abs_of_pos dp,Finset.sum_div]
      _ ≤ ((N*A.card+N*D.card)/2)/(N*D.card) := by
        apply div_le_div_of_nonneg_right _ denom.le
        exact (Finset.sum_le_sum fun l _ ↦ each l).trans_eq (by
          rw [←Finset.sum_div,Finset.sum_add_distrib,ea,ed])
      _ = _ := by field_simp [np.ne',dp.ne'];ring
  intro x room
  have dotSub (l : Vec k n) (v : Γ) :
      -dot l (ρ v)+dot l (ρ x)=dot l (ρ (x-v)) := by
    simp only [map_sub,dot,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib];abel
  have rearrange (l : Vec k n) :
      FA l*FD l*ψ (dot l (ρ x))=∑ v ∈ D,χ v*(FA l*ψ (dot l (ρ (x-v)))) := by
    simp only [FD,boxSample,Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [←dotSub l v,AddChar.map_add_eq_mul]
    ring
  have evalSum : (∑ l,FA l*FD l*ψ (dot l (ρ x)))=χ x*((N*D.card:ℝ):ℂ) := by
    simp_rw [rearrange]
    rw [Finset.sum_comm]
    have each (v : Γ) (hv : v∈D) :
        (∑ l,χ v*(FA l*ψ (dot l (ρ (x-v)))))=χ x*(Fintype.card k:ℂ)^n := by
      rw [←Finset.mul_sum,boxSample_inversion ψ nontriv ρ χ A Ainj (room v hv),
        ←mul_assoc,←add,add_sub_cancel]
    rw [Finset.sum_congr rfl each]
    simp [N];ring
  calc
    _ = (∑ l,FA l*FD l*ψ (dot l (ρ x)))/((N*D.card:ℝ):ℂ) := by
      simp only [c,div_mul_eq_mul_div,Finset.sum_div]
    _ = _ := by rw [evalSum,mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr denom.ne')]

end DimensionGrowth
