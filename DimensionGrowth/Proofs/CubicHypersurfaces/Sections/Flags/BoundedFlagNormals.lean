/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.FlagNormalPencil
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Bounded integer coefficients for an integral surface flag with any
prescribed row supports. The successive specializations keep the normals
in the same input frame, including its prescribed minimum-width prefixes. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Matrix
namespace DimensionGrowth

variable {K : Type} [Field K] {n r m : ℕ}

def normalFlagKernel (z : Fin m → Vec K n) (M : Matrix (Fin r) (Fin m) K) :=
  LinearMap.ker (Matrix.of (flagNormalRows z M)).mulVecLin

private theorem flagRows_independent (dims : r+4 = n) (z : Fin m → Vec K n)
    (M : Matrix (Fin r) (Fin m) K) (rank : finrank K (normalFlagKernel z M) = 4) :
    LinearIndependent K (flagNormalRows z M) := by
  let A := Matrix.of (flagNormalRows z M)
  have eq := coordinateAnnihilator_rank (Submodule.span K (Set.range A.row))
  rw [coordinateAnnihilator_frame] at eq
  change finrank K (Submodule.span K (Set.range (flagNormalRows z M))) +
    finrank K (normalFlagKernel z M) = n at eq
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  rw [Fintype.card_fin]
  change r = finrank K (Submodule.span K (Set.range (flagNormalRows z M)))
  omega

private theorem flagEntryKernel (z : Fin m → Vec K n) (M : Matrix (Fin (r+1)) (Fin m) K)
    (i : Fin (r+1)) (j : Fin m) (t : K) :
    let H := LinearMap.ker (Matrix.of (flagNormalRows z M ∘ i.succAbove)).mulVecLin
    let v := ∑ k ∈ Finset.univ.erase j, M i k • z k
    normalFlagKernel z (M.updateRow i (Function.update (M i) j t)) =
      flagPencilKernel H (-(dotProductEquiv K (Fin n) v)) (dotProductEquiv K (Fin n) (z j)) t := by
  classical
  dsimp only
  let N := M.updateRow i (Function.update (M i) j t)
  let v := ∑ k ∈ Finset.univ.erase j, M i k • z k
  have changed : flagNormalRows z N i = t • z j + v := by
    change (∑ k, N i k • z k) = _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp only [N,Matrix.updateRow_self,Function.update_self]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have fixed (b : Fin r) : flagNormalRows z N (i.succAbove b) = flagNormalRows z M (i.succAbove b) := by
    simp [N,flagNormalRows]
  have atRow (x : Vec K n) : flagNormalRows z N i ⬝ᵥ x = 0 ↔ -(v ⬝ᵥ x) = t*(z j ⬝ᵥ x) := by
    rw [changed,add_dotProduct,smul_dotProduct,smul_eq_mul]
    constructor <;> intro h <;> linear_combination -h
  ext x
  rw [mem_flagPencilKernel]
  change (Matrix.of (flagNormalRows z N) *ᵥ x = 0) ↔
    (Matrix.of (flagNormalRows z M ∘ i.succAbove) *ᵥ x = 0) ∧ -(v ⬝ᵥ x) = t*(z j ⬝ᵥ x)
  constructor
  · intro h
    refine ⟨funext fun b ↦ ?_,(atRow x).mp (congrFun h i)⟩
    change flagNormalRows z M (i.succAbove b) ⬝ᵥ x = 0
    rw [← fixed]; exact congrFun h (i.succAbove b)
  · rintro ⟨h,atI⟩
    funext a
    by_cases ai : a = i
    · exact ai ▸ (atRow x).mpr atI
    · obtain ⟨b,rfl⟩ := Fin.exists_succAbove_eq ai
      change flagNormalRows z N (i.succAbove b) ⬝ᵥ x = 0
      rw [fixed]; exact congrFun h b

/-- Starting with an actual integral section, one can specialize any set
of entries to the same integer grid. Entries outside that set stay fixed. -/
theorem normalFlag_integerGrid :
    ∃ D : ℕ, ∀ (K : Type) [Field K] [CharZero K] (n r m : ℕ), r+1+4 = n →
      ∀ (F : Poly K n), F.IsHomogeneous 3 → ∀ (z : Fin m → Vec K n)
      (M : Matrix (Fin (r+1)) (Fin m) K), integralCubicFrameOn F (normalFlagKernel z M) →
      ∀ S : Finset (Fin (r+1) × Fin m), ∃ N : Matrix (Fin (r+1)) (Fin m) K,
        integralCubicFrameOn F (normalFlagKernel z N) ∧
        (∀ p ∈ S, ∃ a : Fin (D+1), N p.1 p.2 = (a.val:K)) ∧
        ∀ p ∉ S, N p.1 p.2 = M p.1 p.2 := by
  classical
  obtain ⟨D,pencil⟩ := flagNormalPencil_bounded
  refine ⟨D,?_⟩
  intro K _ _ n r m dims F hom z M good S
  induction S using Finset.induction with
  | empty => exact ⟨M,good,by simp,fun _ _ ↦ rfl⟩
  | @insert p S fresh ih =>
    obtain ⟨N,geo,small,fixed⟩ := ih
    obtain ⟨i,j⟩ := p
    let A := flagNormalRows z N
    have ind : LinearIndependent K A := flagRows_independent dims z N (integralCubicFrame_rank geo)
    let H := LinearMap.ker (Matrix.of (A ∘ i.succAbove)).mulVecLin
    have rank : finrank K H = 5 := by
      have eq := coordinateAnnihilator_rank (Submodule.span K (Set.range (Matrix.of (A ∘ i.succAbove)).row))
      rw [coordinateAnnihilator_frame] at eq
      change finrank K (Submodule.span K (Set.range (A ∘ i.succAbove))) + finrank K H = n at eq
      rw [finrank_span_eq_card (ind.comp i.succAbove Fin.succAbove_right_injective),Fintype.card_fin] at eq
      omega
    let f := -(dotProductEquiv K (Fin n) (∑ k ∈ Finset.univ.erase j, N i k • z k))
    let g := dotProductEquiv K (Fin n) (z j)
    let next (t : K) := N.updateRow i (Function.update (N i) j t)
    have ker (t) : normalFlagKernel z (next t) = flagPencilKernel H f g t := flagEntryKernel z N i j t
    have old : next (N i j) = N := by simp [next]
    obtain ⟨a,hit⟩ := pencil K n F hom H rank f g (N i j) (by rwa [← ker,old])
    let N' := next (a.val:K)
    have others (p : Fin (r+1) × Fin m) (ne : p ≠ (i,j)) : N' p.1 p.2 = N p.1 p.2 := by
      obtain ⟨h,k⟩ := p
      by_cases e : h = i
      · subst h
        have kj : k ≠ j := fun eq ↦ ne (eq ▸ rfl)
        simp [N',next,Function.update_of_ne kj]
      · simp [N',next,Matrix.updateRow_ne e]
    refine ⟨N',(ker _).symm ▸ hit,?_,?_⟩
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | h
      · exact ⟨a,by simp [N',next]⟩
      · rw [others p (fun eq ↦ fresh (eq ▸ h))]; exact small p h
    · intro p hp
      rw [Finset.mem_insert,not_or] at hp
      exact (others p hp.1).trans (fixed p hp.2)

/-- The uniform integrality-open choice in the actual flag rows of the short-section counts for
cubic fivefolds and sixfolds. The width depends only on the fixed field, and works for every frame
and both lists of normal indices. -/
theorem admissibleSurfaceFlag_of_integralKernel (K : Type) [Field K] [NumberField K] :
    ∃ E ≥ (1:ℝ), ∀ (n r m : ℕ), r+1+4 = n → ∀ (F : Poly K n), F.IsHomogeneous 3 →
      ∀ (z : Fin m → Vec K n) (I : Fin (r+1) → Fin m) (M : Matrix (Fin (r+1)) (Fin m) K),
      (∀ i j, I i < j → M i j = 0) → integralCubicFrameOn F (normalFlagKernel z M) →
      admissibleSurfaceFlag F z I E := by
  classical
  obtain ⟨D,grid⟩ := normalFlag_integerGrid
  let E := ((D+1:ℕ):ℝ)^finrank ℚ K
  have unit : 1 ≤ E := one_le_pow₀ (by exact_mod_cast Nat.succ_pos D)
  refine ⟨E,unit,?_⟩
  intro n r m dims F hom z I M supp good
  let S := Finset.univ.filter fun p : Fin (r+1) × Fin m ↦ p.2 ≤ I p.1
  obtain ⟨N,geo,small,fixed⟩ := grid K n r m dims F hom z M good S
  have supportN (i j) (out : I i < j) : N i j = 0 :=
    (fixed (i,j) (by simpa [S] using not_le.mpr out)).trans (supp i j out)
  have entry (i j) : ∃ a : Fin (D+1), N i j = (a.val:K) := by
    by_cases h : j ≤ I i
    · exact small (i,j) (by simpa [S] using h)
    · exact ⟨0,by simp [supportN i j (lt_of_not_ge h)]⟩
  refine ⟨N,fun i ↦ ⟨fun j ↦ ?_,fun j v ↦ ?_⟩,supportN,
    flagRows_independent dims z N (integralCubicFrame_rank geo),Or.inr (integralCubicFrame_columns geo)⟩
  · obtain ⟨a,ha⟩ := entry i j
    rw [ha]; exact isIntegral_natCast (R := ℤ) _
  · obtain ⟨a,ha⟩ := entry i j
    rw [ha,v.map_natCast]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast a.isLt.le) _

end DimensionGrowth
