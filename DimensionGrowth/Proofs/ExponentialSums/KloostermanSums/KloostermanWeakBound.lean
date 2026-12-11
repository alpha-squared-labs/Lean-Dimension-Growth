/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.KloostermanSums.KloostermanTranslationCurves
public import DimensionGrowth.Proofs.Algebra.FiniteFields.FiniteFieldTranslateSums
import Mathlib.Tactic

/-! A fixed-characteristic square-root estimate for ordinary Kloosterman
sums. Average the point counts of all additive translates against the
character. Their exact total converts a one-sided bound into cancellation. -/

public noncomputable section
open scoped Classical
namespace DimensionGrowth

variable {k : Type} [Field k] [Fintype k]

private theorem kloosterman_deficit [DecidableEq k] (ψ : AddChar k ℂ) (nt : ψ≠1) (z : k)
    (v : k → k) (kill : ∀ y, ψ (v y)=1) (B : ℕ)
    (bound : ∀ t : k, (Finset.univ.filter (fun w : k×k ↦
      w.2≠0 ∧ w.2+z/w.2=v w.1+t)).card ≤ Fintype.card k+B) :
    ‖kloostermanSum ψ 1 z‖ ≤ B+1 := by
  let S := Finset.univ.erase (0:k)
  have estimate := finiteField_translatePhase_bound ψ nt S (fun x ↦ x+z/x) v kill B (fun t ↦ by
    have cap : ((Finset.univ.filter (fun w : k×k ↦ w.2≠0 ∧ w.2+z/w.2=v w.1+t)).card:ℝ) ≤
        (Fintype.card k:ℝ)+B := by exact_mod_cast bound t
    convert cap using 1
    apply congrArg (fun T : Finset (k×k) ↦ (T.card:ℝ))
    ext w
    simp [S,sub_eq_iff_eq_add,add_comm (v w.1) t])
  have size : (S.card:ℝ)+1=Fintype.card k := by
    exact_mod_cast Finset.card_erase_add_one (Finset.mem_univ (0:k))
  have eq : kloostermanSum ψ 1 z = ∑ x ∈ S, ψ (x+z/x) := by
    rw [kloostermanSum,←Finset.sum_erase_add _ _ (Finset.mem_univ (0:k))]
    simp only [ite_true,add_zero,one_mul]
    exact Finset.sum_congr rfl fun x hx ↦ ite_eq_right (Finset.mem_erase.mp hx).1
  rw [eq]
  linarith

/-- A uniform square-root estimate with a constant depending only on the
odd characteristic. In particular this same constant works in every
quadratic extension used to recover the sharp Weil constant. -/
theorem kloosterman_fixedCharacteristic (p : ℕ) (hp : p.Prime) (odd : p≠2) :
    ∃ C : ℝ, ∀ (k : Type) [Field k] [Fintype k] [DecidableEq k], ringChar k=p →
      ∀ (ψ : AddChar k ℂ), ψ≠1 → ∀ z : k, z≠0 →
      ‖kloostermanSum ψ 1 z‖ ≤ C*Real.sqrt (residueSize k) := by
  obtain ⟨D,translate⟩ := kloosterman_translate_count p hp odd
  refine ⟨(D:ℝ)+1,?_⟩
  intro k _ _ _ char ψ nt z nz
  let : Fact p.Prime := ⟨hp⟩
  let : CharP k p := char ▸ ringChar.charP k
  let L := (frobenius k p).toAddMonoidHom-AddMonoidHom.id k
  have eval (y : k) : L y=y^p-y := rfl
  obtain ⟨u,nu,kill⟩ := finiteField_annihilatingFrequency ψ nt L (by rw [eval,one_pow,sub_self])
  have bound := kloosterman_deficit ψ nt z (fun y ↦ u*(y^p-y)) kill (D*(Fintype.card k).sqrt)
    (fun t ↦ by
      convert translate k char z u t nz nu using 1
      apply congrArg Finset.card
      ext w
      simp)
  have root : (1:ℝ) ≤ Real.sqrt (residueSize k) := Real.one_le_sqrt.mpr
    (by unfold residueSize; exact_mod_cast (Fintype.card_pos (α:=k)))
  have low : ((Fintype.card k).sqrt : ℝ) ≤ Real.sqrt (residueSize k) := Real.nat_sqrt_le_real_sqrt
  have scale := mul_le_mul_of_nonneg_left low (Nat.cast_nonneg D (α:=ℝ))
  push_cast at bound
  calc
    _ ≤ (D:ℝ)*((Fintype.card k).sqrt:ℝ)+1 := bound
    _ ≤ ((D:ℝ)+1)*Real.sqrt (residueSize k) := by rw [add_mul,one_mul]; exact add_le_add scale root

end DimensionGrowth
