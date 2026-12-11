/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FrobeniusPhaseFixedSpace
public import DimensionGrowth.Proofs.ExponentialSums.GaussSums.QuadraticSums
import all DimensionGrowth.Proofs.ExponentialSums.GaussSums.QuadraticSums
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Sharp square-root cancellation for Frobenius forms with any quadratic
perturbation. The difference character is linear and its radical embeds
in a semilinear system in twice the original number of variables. -/
public noncomputable section
open Matrix
open scoped Classical Matrix
namespace DimensionGrowth
variable {k : Type} [Field k] [Fintype k] {n : ℕ}

@[expose] def frobeniusQuadraticPhase (σ : k ≃+* k) (A B : Mat k n) (v : Vec k n) (w : k) (x : Vec k n) : k :=
  (σ ∘ x) ⬝ᵥ A *ᵥ x + x ⬝ᵥ B *ᵥ x + v ⬝ᵥ x + w

private theorem automorphismCharacter (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (σ : k ≃+* k) :
    ∃ r : k, ∀ x, ψ (σ x) = ψ (r*x) := by
  have bij := (Fintype.bijective_iff_injective_and_card ψ.mulShift).mpr
    ⟨AddChar.to_mulShift_inj_of_isPrimitive (AddChar.IsPrimitive.of_ne_one nt),AddChar.card_eq.symm⟩
  obtain ⟨r,eq⟩ := bij.surjective (ψ.compAddMonoidHom σ.toRingHom.toAddMonoidHom)
  exact ⟨r,fun x ↦ (DFunLike.congr_fun eq x).symm⟩

private def differenceFrequency (σ : k ≃+* k) (A B : Mat k n) (r : k) (t : Vec k n) : Vec k n :=
  r • (σ.symm ∘ (A *ᵥ t)) + Aᵀ *ᵥ (σ ∘ t) + (B+Bᵀ) *ᵥ t

private theorem frequency_card (σ : k ≃+* k) (A B : Mat k n) (unit : A.det ≠ 0) (r : k) :
    (Finset.univ.filter (fun t ↦ differenceFrequency σ A B r t = 0)).card ≤
      (Fintype.card {a : k // σ a = a}) ^ (n+n) := by
  let V := (Fin n ⊕ Fin n) → k
  let left : V →ₗ[k] Vec k n := LinearMap.pi (fun i ↦ LinearMap.proj (Sum.inl i))
  let right : V →ₗ[k] Vec k n := LinearMap.pi (fun i ↦ LinearMap.proj (Sum.inr i))
  let T := Aᵀ.toLinearEquiv' (Aᵀ.invertibleOfIsUnitDet (by simpa using unit.isUnit))
  let h := T.symm.toLinearMap.comp (-((r • right) + (B+Bᵀ).mulVecLin.comp left))
  let g := A.mulVecLin.comp left
  let L : V →ₗ[k] V := LinearMap.pi (Sum.elim (fun i ↦ (LinearMap.proj i).comp h)
    (fun i ↦ (LinearMap.proj i).comp g))
  let j (t : Vec k n) : V := Sum.elim t (σ.symm ∘ (A *ᵥ t))
  let S := Finset.univ.filter (fun t ↦ differenceFrequency σ A B r t = 0)
  have fixed (x : V) (hx : x ∈ S.image j) (i) : σ (x i) = L x i := by
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hx
    rcases i with a|a
    · have freq := (Finset.mem_filter.mp ht).2
      change r • (σ.symm ∘ (A *ᵥ t)) + T (σ ∘ t) + (B+Bᵀ) *ᵥ t = 0 at freq
      have eq : T (σ ∘ t) = -(r • (σ.symm ∘ (A *ᵥ t)) + (B+Bᵀ) *ᵥ t) := by
        apply eq_neg_of_add_eq_zero_left
        simpa only [add_assoc, add_left_comm, add_comm] using freq
      exact congrFun ((T.eq_symm_apply).mpr eq) a
    · exact σ.apply_symm_apply _
  have inj : Function.Injective j := fun _ _ eq ↦ funext fun i ↦ congrFun eq (.inl i)
  simpa only [Fintype.card_sum,Fintype.card_fin,Finset.card_image_of_injective _ inj,S] using
    semilinearSystem_card σ L (S.image j) fixed

omit [Fintype k] in
private theorem difference_character (ψ : AddChar k ℂ) (σ : k ≃+* k) (r : k)
    (shift : ∀ x, ψ (σ x) = ψ (r*x)) (A B : Mat k n) (v t y : Vec k n) (w : k) :
    let f := frobeniusQuadraticPhase σ A B v w
    ψ (f (t+y) - f y) = ψ (f t-w) * ψ (dot (differenceFrequency σ A B r t) y) := by
  let z := σ.symm ∘ (A *ᵥ t)
  have pairing : (σ ∘ y) ⬝ᵥ (A *ᵥ t) = σ (z ⬝ᵥ y) := by
    rw [dotProduct_comm (σ ∘ y)]
    simp [dotProduct,z,map_sum]
  have move (M : Mat k n) (x : Vec k n) : x ⬝ᵥ M *ᵥ y = (Mᵀ *ᵥ x) ⬝ᵥ y := by
    rw [dotProduct_mulVec,mulVec_transpose]
  have dist : σ ∘ (t+y) = (σ ∘ t) + (σ ∘ y) := by ext i; exact map_add _ _ _
  have diff : frobeniusQuadraticPhase σ A B v w (t+y) - frobeniusQuadraticPhase σ A B v w y =
      (frobeniusQuadraticPhase σ A B v w t - w) + σ (z ⬝ᵥ y) +
        ((Aᵀ *ᵥ (σ ∘ t)) ⬝ᵥ y + ((B+Bᵀ) *ᵥ t) ⬝ᵥ y) := by
    simp only [frobeniusQuadraticPhase,dist,mulVec_add,add_dotProduct,dotProduct_add,
      add_mulVec,pairing,move A (σ ∘ t),move B t,dotProduct_comm y (B *ᵥ t)]
    ring
  change ψ _ = ψ _ * ψ ((differenceFrequency σ A B r t) ⬝ᵥ y)
  rw [diff]
  simp only [differenceFrequency,add_dotProduct,smul_dotProduct,smul_eq_mul,ψ.map_add_eq_mul,shift,z]
  ring

theorem frobeniusQuadraticPhase_bound (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (σ : k ≃+* k)
    (D : ℕ) (large : 1 < D) (power : ∀ x, σ x = x^D) (A B : Mat k n)
    (unit : A.det ≠ 0) (v : Vec k n) (w : k) :
    ‖phaseSum ψ Set.univ (frobeniusQuadraticPhase σ A B v w)‖ ≤ (D:ℝ)^n * residueSize k^((n:ℝ)/2) := by
  let f := frobeniusQuadraticPhase σ A B v w
  obtain ⟨r,shift⟩ := automorphismCharacter ψ nt σ
  let freq := differenceFrequency σ A B r
  have row (t : Vec k n) : ‖∑ y, ψ (f (t+y) - f y)‖ = if freq t = 0 then (residueSize k)^n else 0 := by
    simp_rw [show ∀ y, ψ (f (t+y) - f y) = ψ (f t-w) * ψ (dot (freq t) y) from
      fun y ↦ difference_character ψ σ r shift A B v t y w]
    rw [←Finset.mul_sum,sum_char_dot ψ nt,norm_mul,AddChar.norm_apply,one_mul]
    split_ifs <;> simp [residueSize]
  have small := (frequency_card σ A B unit r).trans
    (Nat.pow_le_pow_left (frobenius_fixedScalars_card σ D large power) _)
  have sq := norm_sum_le Finset.univ (fun t : Vec k n ↦ ∑ y : Vec k n, ψ (f (t+y)-f y))
  rw [←phase_norm_sq,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] at sq
  simp_rw [row] at sq
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul] at sq
  have qpos : 0 ≤ residueSize k := Nat.cast_nonneg _
  have bound : ‖phaseSum ψ Set.univ f‖^2 ≤ (D:ℝ)^(n+n)*(residueSize k)^n :=
    sq.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast small) (pow_nonneg qpos _))
  have realPow : (residueSize k^((n:ℝ)/2))^2 = (residueSize k)^n := by
    rw [←Real.rpow_natCast _ 2,←Real.rpow_mul qpos, Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num),Real.rpow_natCast]
  rw [←sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (Real.rpow_nonneg qpos _)),mul_pow,realPow]
  simpa only [pow_add,pow_two] using bound

end DimensionGrowth
