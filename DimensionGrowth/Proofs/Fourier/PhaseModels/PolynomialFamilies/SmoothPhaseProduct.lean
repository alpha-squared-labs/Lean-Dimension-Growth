/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.FrobeniusPolynomialLeading
public import DimensionGrowth.Proofs.WeilTheory.PolynomialSums.TraceSeparatedPolynomialWeil

/-! Product reduction for the smooth-leading-form estimate over the
original summation field. Each smooth factor retains its exact degree
and its own number of variables. -/
@[expose] public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k] [Fintype k] {m : ℕ}

def SmoothPhaseEstimate (F : Poly k m) (ψ : AddChar k ℂ) : Prop :=
  ‖phaseSum ψ Set.univ (fun x ↦ eval x F)‖ ≤
    ((F.totalDegree-1:ℕ):ℝ)^m * residueSize k^((m:ℝ)/2)

/-- A splitting is over k, involves the whole phase, and exhibits
two strictly smaller positive-dimensional smooth factors. -/
def HasSmoothPhaseSplit (F : Poly k m) : Prop :=
  ∃ (a b : ℕ), 0 < a ∧ 0 < b ∧ a+b = m ∧ ∃ (G : Poly k a) (H : Poly k b)
    (e : Vec k m ≃ᵃ[k] (Vec k a × Vec k b)) (w : k),
    G.totalDegree = F.totalDegree ∧ H.totalDegree = F.totalDegree ∧
    singularCone (atInfinity G) ⊆ {0} ∧ singularCone (atInfinity H) ⊆ {0} ∧
    ∀ x, eval x F = w + eval (e x).1 G + eval (e x).2 H

theorem smoothPhaseEstimate_of_split (F : Poly k m) (ψ : AddChar k ℂ) (split : HasSmoothPhaseSplit F)
    (smaller : ∀ j < m, ∀ G : Poly k j, G.totalDegree = F.totalDegree →
      singularCone (atInfinity G) ⊆ {0} → SmoothPhaseEstimate G ψ) : SmoothPhaseEstimate F ψ := by
  obtain ⟨a,b,pa,pb,dim,G,H,e,w,dG,dH,sG,sH,values⟩ := split
  have hG := smaller a (by omega) G dG sG
  have hH := smaller b (by omega) H dH sH
  have factor : phaseSum ψ Set.univ (fun x ↦ eval x F) =
      ψ w * phaseSum ψ Set.univ (fun x ↦ eval x G) * phaseSum ψ Set.univ (fun x ↦ eval x H) := by
    simp only [phaseSum,Set.mem_univ,ite_true]
    rw [←e.symm.toEquiv.sum_comp (fun x ↦ ψ (eval x F)),Fintype.sum_prod_type]
    simp only [AffineEquiv.coe_toEquiv,values,AffineEquiv.apply_symm_apply,ψ.map_add_eq_mul,
      ←Finset.mul_sum,←Finset.sum_mul]
  unfold SmoothPhaseEstimate at hG hH ⊢
  rw [factor,norm_mul,norm_mul,AddChar.norm_apply,one_mul]
  have qpos : 0 < residueSize k := Nat.cast_pos.mpr Fintype.card_pos
  apply (mul_le_mul hG hH (norm_nonneg _) (mul_nonneg (by positivity) (Real.rpow_nonneg qpos.le _))).trans_eq
  rw [dG,dH]
  generalize ((F.totalDegree-1:ℕ):ℝ) = c
  rw [←dim,Nat.cast_add,add_div,Real.rpow_add qpos,pow_add]
  ring

/-- When q ≤ (d−1)² the full sharp coefficient already dominates the
trivial count, in every dimension. -/
theorem smoothPhaseEstimate_of_small_field (F : Poly k m) (ψ : AddChar k ℂ)
    (small : Fintype.card k ≤ (F.totalDegree-1)^2) : SmoothPhaseEstimate F ψ := by
  have triv : ‖phaseSum ψ Set.univ (fun x ↦ eval x F)‖ ≤ (residueSize k)^m := by
    simp only [phaseSum,Set.mem_univ,ite_true]
    apply (norm_sum_le _ _).trans_eq
    simp [AddChar.norm_apply,Vec,residueSize]
  have qpos : 0 ≤ residueSize k := Nat.cast_nonneg _
  have sqrtLe : Real.sqrt (residueSize k) ≤ ((F.totalDegree-1:ℕ):ℝ) := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity,by unfold residueSize; exact_mod_cast small⟩
  have power : (Real.sqrt (residueSize k))^m = residueSize k^((m:ℝ)/2) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_natCast _ m,←Real.rpow_mul qpos]
    congr 1
    ring
  unfold SmoothPhaseEstimate
  apply triv.trans
  rw [←power,←mul_pow]
  apply pow_le_pow_left₀ qpos
  simpa only [Real.mul_self_sqrt qpos] using mul_le_mul_of_nonneg_right sqrtLe (Real.sqrt_nonneg (residueSize k))

end DimensionGrowth
