/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.CoefficientHeights.WeightedFlagPivot
import Mathlib.Logic.Equiv.Fin.Basic

/-! The geometric columns adapted to the flag of dimensions five and
seven in the essential eight-dimensional space. -/

public noncomputable section
open Module Submodule
namespace DimensionGrowth

/-- Reinsert a pivot and keep the order already assigned to the other columns. -/
def prependWeightPivot {m : ℕ} (p : Fin (m+1)) (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m+1)) :=
  ((finSuccEquiv m).trans (Equiv.optionCongr σ)).trans (finSuccEquiv' p).symm

@[simp] theorem prependWeightPivot_zero {m : ℕ} (p : Fin (m+1)) (σ : Equiv.Perm (Fin m)) :
    prependWeightPivot p σ 0 = p := by simp [prependWeightPivot]

@[simp] theorem prependWeightPivot_succ {m : ℕ} (p : Fin (m+1)) (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    prependWeightPivot p σ i.succ = p.succAbove (σ i) := by simp [prependWeightPivot]

theorem fiveSpace_weightedFlag {k : Type} [Field k] (w : Vec ℝ 8) (S H : Submodule k (Vec k 8))
    (sub : S ≤ H) (ds : finrank k S = 5) (dh : finrank k H = 7) :
    ∃ (σ : Equiv.Perm (Fin 8)) (x : Fin 8 → Vec k 8),
      (∀ i, supportedAtWeight w (w (σ i)) (x i)) ∧ x 0 ∉ H ∧
      x 1 ∈ H ∧ x 1 ∉ S ∧ x 2 ∈ H ∧ x 2 ∉ S ∧
      span k (Set.range (fun i : Fin 5 ↦ x (Fin.natAdd 3 i))) = S ∧
      (S ⊔ k ∙ (x 2)) ⊔ k ∙ (x 1) = H := by
  classical
  let b := Pi.basisFun k (Fin 8)
  have support (i : Fin 8) : supportedAtWeight w (w i) (b i) := by
    intro j h
    by_contra! expensive
    have ij : j ≠ i := fun e ↦ lt_irrefl _ (e ▸ expensive)
    exact h (by simp [b,Pi.basisFun_apply,Pi.single_eq_of_ne ij])
  obtain ⟨p₀,b₁,_,outH,h₁,s₁⟩ := weightedSubspacePivot w w b H ⊤ support b.span_eq le_top
    (by rw [dh,finrank_top,finrank_fin_fun])
  obtain ⟨a,ha,notS⟩ : ∃ a ∈ H, a ∉ S := by
    by_contra! contained
    have := Submodule.finrank_mono (show H ≤ S from contained)
    omega
  let D := S ⊔ k ∙ a
  have dD : finrank k D = 6 := (Submodule.finrank_sup_span_singleton notS).trans (by omega)
  have sD : S ≤ D := le_sup_left
  have dH : D ≤ H := sup_le sub ((span_singleton_le_iff_mem _ _).mpr ha)
  obtain ⟨p₁,b₂,in₁,outD,h₂,s₂⟩ := weightedSubspacePivot w (w ∘ p₀.succAbove) b₁ D H h₁ s₁ dH (by omega)
  obtain ⟨p₂,b₃,in₂,outS,h₃,s₃⟩ := weightedSubspacePivot w ((w ∘ p₀.succAbove) ∘ p₁.succAbove) b₂ S D h₂ s₂ sD
    (by omega)
  let σ := prependWeightPivot p₀ (prependWeightPivot p₁ (prependWeightPivot p₂ (Equiv.refl _)))
  let x : Fin 8 → Vec k 8 := Fin.cons (b p₀) (Fin.cons (b₁ p₁) (Fin.cons (b₂ p₂) b₃))
  have last (i : Fin 5) : Fin.natAdd 3 i = i.succ.succ.succ := Fin.ext (by simp [Fin.natAdd]; omega)
  have lastCols (i : Fin 5) : x (Fin.natAdd 3 i) = b₃ i := by
    rw [last]; simp only [x,Fin.cons_succ]
  refine ⟨σ,x,?_,outH,in₁,fun h ↦ outD (sD h),dH in₂,outS,by simpa only [lastCols] using s₃,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => simpa only [x,σ,Fin.cons_zero,prependWeightPivot_zero] using support p₀
    | succ i =>
      cases i using Fin.cases with
      | zero => simpa only [x,σ,Fin.cons_zero,Fin.cons_succ,prependWeightPivot_zero,prependWeightPivot_succ] using h₁ p₁
      | succ i =>
        cases i using Fin.cases with
        | zero => simpa only [x,σ,Fin.cons_zero,Fin.cons_succ,prependWeightPivot_zero,prependWeightPivot_succ,
            Function.comp_apply] using h₂ p₂
        | succ i => simpa only [x,σ,Fin.cons_succ,prependWeightPivot_succ,Equiv.refl_apply,
            Function.comp_apply] using h₃ i
  · have first : S ⊔ k ∙ (b₂ p₂) = D := Submodule.eq_of_le_of_finrank_eq
      (sup_le sD ((span_singleton_le_iff_mem _ _).mpr in₂)) ((Submodule.finrank_sup_span_singleton outS).trans (by omega))
    change (S ⊔ k ∙ (b₂ p₂)) ⊔ k ∙ (b₁ p₁) = H
    rw [first]
    exact Submodule.eq_of_le_of_finrank_eq (sup_le dH ((span_singleton_le_iff_mem _ _).mpr in₁))
      ((Submodule.finrank_sup_span_singleton outD).trans (by omega))

end DimensionGrowth
