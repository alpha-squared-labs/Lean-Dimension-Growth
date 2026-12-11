/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.PolynomialSums.UnivariateCubicWeil
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.Tactic

/-! Over every finite field of characteristic prime to three the sharp
WEIL1 estimate factors in every dimension when an affine change of
coordinates separates the entire cubic phase. -/

public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] {m : ℕ}

/-- After one affine change over the field all terms split as a sum of
one-variable cubics, each with nonzero cubic coefficient. -/
def AffinelySeparatedCubic (F : Poly k m) : Prop :=
  ∃ (e : Vec k m ≃ᵃ[k] Vec k m) (w : k) (a b c d : Vec k m),
    (∀ i, a i≠0) ∧ ∀ x, eval (e x) F=w+∑ i, cubicValue (a i) (b i) (c i) (d i) (x i)

theorem affinelySeparatedCubic_phase_bound [Fintype k] (ψ : AddChar k ℂ) (nt : ψ≠1)
    (p3 : ringChar k≠3) (F : Poly k m) (rep : AffinelySeparatedCubic F) :
    ‖phaseSum ψ Set.univ (fun x ↦ eval x F)‖ ≤ 2^m*residueSize k^((m:ℝ)/2) := by
  obtain ⟨e,w,a,b,c,d,na,split⟩ := rep
  have additive (g : Fin m → k) (s : Finset (Fin m)) : ψ (∑ i ∈ s, g i)=∏ i ∈ s, ψ (g i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => simp [hi,ψ.map_add_eq_mul,ih]
  have factor : phaseSum ψ Set.univ (fun x ↦ eval x F)=ψ w*∏ i, cubicCharacterSum ψ (a i) (b i) (c i) (d i) := by
    simp only [phaseSum,Set.mem_univ,ite_true]
    rw [←e.toEquiv.sum_comp (fun x ↦ ψ (eval x F))]
    change (∑ x : Vec k m, ψ (eval (e x) F))=_
    simp only [split,ψ.map_add_eq_mul,additive,←Finset.mul_sum]
    exact congrArg (fun z : ℂ ↦ ψ w*z) (Fintype.prod_sum
      (fun i t ↦ ψ (cubicValue (a i) (b i) (c i) (d i) t))).symm
  rw [factor,norm_mul,AddChar.norm_apply,one_mul,norm_prod]
  calc
    _ ≤ ∏ _i : Fin m, 2*Real.sqrt (residueSize k) := Finset.prod_le_prod₀
      (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ cubicCharacterSum_bound ψ nt p3 _ _ _ _ (na i))
    _ = _ := by
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_pow]
      rw [Real.sqrt_eq_rpow,←Real.rpow_natCast (residueSize k ^ (1/(2:ℝ))) m,
        ←Real.rpow_mul (show 0≤residueSize k from Nat.cast_nonneg _)]
      congr 2
      ring

end DimensionGrowth
