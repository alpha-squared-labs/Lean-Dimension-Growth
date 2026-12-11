/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.PolynomialSums.UnivariatePolynomialWeil
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonSeparatedHypersurface

/-! Restriction of scalars for separated phases. Each coordinate block may
be a different finite extension of the summation field. -/
@[expose] public noncomputable section
open scoped Classical
open MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] [Fintype k] {m h : ℕ}

structure TraceSeparatedPhase (F : Poly k m) (h : ℕ) where
  field : Fin h → Type
  [isField : ∀ i, Field (field i)]
  [points : ∀ i, Fintype (field i)]
  [base : ∀ i, Algebra k (field i)]
  coordinates : Vec k m ≃ᵃ[k] ((i : Fin h) → field i)
  polynomial : (i : Fin h) → Polynomial (field i)
  degree : ∀ i, (polynomial i).natDegree = F.totalDegree
  constant : k
  values : ∀ x, eval x F = constant + ∑ i, Algebra.trace k (field i) ((polynomial i).eval (coordinates x i))

attribute [instance] TraceSeparatedPhase.isField TraceSeparatedPhase.points TraceSeparatedPhase.base

omit [Fintype k] in
theorem TraceSeparatedPhase.blocks_le {F : Poly k m} (P : TraceSeparatedPhase F h) : h ≤ m := by
  have dim := P.coordinates.linear.finrank_eq
  change Module.finrank k (Fin m → k) = Module.finrank k ((i : Fin h) → P.field i) at dim
  rw [Module.finrank_pi,Module.finrank_pi_fintype,Fintype.card_fin] at dim
  have ranks (i : Fin h) : 1 ≤ Module.finrank k (P.field i) := Module.finrank_pos
  calc
    h = ∑ _i : Fin h, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ ranks i
    _ = m := dim.symm

/-- Each trace block contributes one copy of d−1 and the square root of its
field size, so the exponent of d−1 is the number of blocks. -/
theorem TraceSeparatedPhase.bound {F : Poly k m} (P : TraceSeparatedPhase F h)
    (ψ : AddChar k ℂ) (nt : ψ ≠ 1) (tame : (F.totalDegree : k) ≠ 0) :
    ‖phaseSum ψ Set.univ (fun x ↦ eval x F)‖ ≤
      ((F.totalDegree-1:ℕ):ℝ)^h * residueSize k^((m:ℝ)/2) := by
  let θ (i : Fin h) := extendChar (E := P.field i) ψ
  have add (g : Fin h → k) (s : Finset (Fin h)) : ψ (∑ i∈s, g i) = ∏ i∈s, ψ (g i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => simp [hi,ψ.map_add_eq_mul,ih]
  have factor : phaseSum ψ Set.univ (fun x ↦ eval x F) =
      ψ P.constant * ∏ i, ∑ t : P.field i, θ i ((P.polynomial i).eval t) := by
    simp only [phaseSum,Set.mem_univ,ite_true]
    rw [←P.coordinates.symm.toEquiv.sum_comp (fun x ↦ ψ (eval x F))]
    simp only [AffineEquiv.coe_toEquiv,P.values,AffineEquiv.apply_symm_apply,ψ.map_add_eq_mul,add,←Finset.mul_sum]
    exact congrArg (ψ P.constant * ·) (Fintype.prod_sum (fun i t ↦ θ i ((P.polynomial i).eval t))).symm
  have each (i : Fin h) : ‖∑ t : P.field i, θ i ((P.polynomial i).eval t)‖ ≤
      ((F.totalDegree-1:ℕ):ℝ)*Real.sqrt (residueSize (P.field i)) := by
    have nontriv : θ i ≠ 1 := by
      obtain ⟨a,ha⟩ := AddChar.ne_one_iff.mp nt
      obtain ⟨b,hb⟩ := Algebra.trace_surjective k (P.field i) a
      exact AddChar.ne_one_iff.mpr ⟨b,by simpa only [θ,extendChar,AddChar.coe_mk,hb] using ha⟩
    have nz : ((P.polynomial i).natDegree : P.field i) ≠ 0 := by
      rw [P.degree,←map_natCast (algebraMap k (P.field i)),ne_eq,map_eq_zero]
      exact tame
    simpa only [P.degree] using polynomialPhase_weilBound (θ i) nontriv _ nz
  have card : (∏ i, Fintype.card (P.field i)) = (Fintype.card k)^m := by
    simpa only [Vec,Fintype.card_pi,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using (Fintype.card_congr P.coordinates.toEquiv).symm
  have roots : (∏ i, Real.sqrt (residueSize (P.field i))) = residueSize k^((m:ℝ)/2) := by
    rw [←Real.sqrt_prod _ (x := fun i ↦ residueSize (P.field i)) (fun _ _ ↦ Nat.cast_nonneg _),
      show (∏ i, residueSize (P.field i)) = (residueSize k)^m from by unfold residueSize; exact_mod_cast card,
      Real.sqrt_eq_rpow,← Real.rpow_natCast (residueSize k) m,← Real.rpow_mul (show 0 ≤ residueSize k from Nat.cast_nonneg _)]
    congr 1
    ring
  rw [factor,norm_mul,AddChar.norm_apply,one_mul,norm_prod]
  exact (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ each i).trans_eq (by
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,roots])

theorem Marmon.AffinelySeparated.tracePresentation {F : Poly k m} (split : Marmon.AffinelySeparated F) :
    Nonempty (TraceSeparatedPhase F m) := by
  obtain ⟨e,w,f,d,values⟩ := split
  refine ⟨{ field := fun _ ↦ k
            coordinates := e.symm
            polynomial := f
            degree := d
            constant := w
            values := fun x ↦ ?_ }⟩
  simpa only [Algebra.trace_self_apply,AffineEquiv.apply_symm_apply] using values (e.symm x)

end DimensionGrowth
