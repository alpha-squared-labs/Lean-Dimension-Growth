/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalSingleTransform
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalEndpointDivisor

/-! Single transforms on the actual moving-radical endpoint. A nonzero
radical output at every retained direction fixes the scalar. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil
variable {k : Type} [Field k] [Fintype k] {N r : ℕ}

/-- Pull the endpoint open back through the actual quotient. The Fourier
frequency must annihilate the original vertex, and every free vertex
coordinate contributes one factor of q. -/
theorem singleTransform_pullback {n : ℕ} (P : Pencil k N) (O : Set (Vec k 2)) (active : Bool)
    (rank : ∀ t∈O,(P.matrix t).rank=r)
    (live : active=true → ∀ t∈O,∃ a,(P.matrix t) *ᵥ a=0 ∧ dot (fun i ↦ eval t (P.b i)) a≠0) (F : Poly k (N+2))
    (model : ∀ x t, eval (Fin.append x t) F = quad (P.matrix t) x +
      dot (fun i ↦ eval t (P.b i)) x + eval t P.C)
    (L : Vec k n →ₗ[k] Vec k (N+2)) (J : Vec k (N+2) →ₗ[k] Vec k n)
    (split : ∀ y, L (J y) = y) (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2)
    (l : Vec k n) :
    let T := singleFT ψ (centered (linearPullback L F) (L ⁻¹' endpoint O)) l
    (¬ (∀ a ∈ L.ker, dot l a = 0) → T = 0) ∧
      ‖T‖ ≤ residueSize k^((n-(N+2):ℕ) + ((N:ℝ)+(if active then 1 else 2)-r/2)) := by
  classical
  intro T
  let S := endpoint (N:=N) O
  have pull : centered (linearPullback L F) (L ⁻¹' S) = centered F S ∘ L := by
    funext x
    by_cases on : L x ∈ S <;> by_cases van : eval (L x) F = 0 <;>
      simp [Function.comp_apply,centered,Set.mem_preimage,eval_linearPullback L x F,on,van]
  have lift := singleFT_surjectivePullback ψ nt L J split (centered F S) l
  have ann := quotientFourierFrequency_iff L J split l
  have zero (outside : ¬ (∀ a ∈ L.ker, dot l a = 0)) : T = 0 := by
    change singleFT ψ (centered (linearPullback L F) (L ⁻¹' S)) l = 0
    rw [pull]
    exact lift.2 fun same ↦ outside (ann.mp same)
  refine ⟨zero,?_⟩
  have pos : 0 < residueSize k := Nat.cast_pos.mpr Fintype.card_pos
  by_cases on : ∀ a ∈ L.ker, dot l a = 0
  · have dims := L.finrank_range_add_finrank_ker
    have sur : Function.Surjective L := fun y ↦ ⟨J y,split y⟩
    rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at dims
    have dim : finrank k L.ker = n-(N+2) := by omega
    change ‖singleFT ψ (centered (linearPullback L F) (L ⁻¹' S)) l‖ ≤ _
    rw [pull,lift.1 (ann.mpr on),norm_mul,norm_pow,Complex.norm_natCast,dim,
      Real.rpow_add pos,Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left
      (singleTransform P O active rank live F model ψ nt odd (quotientFourierFrequency J l))
      (pow_nonneg pos.le _)
  · rw [zero on,norm_zero]
    exact Real.rpow_nonneg pos.le _

end DimensionGrowth.MovingRadical
