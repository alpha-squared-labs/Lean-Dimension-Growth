/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierPrimeDeckMultiplicities
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.Algebra.DirectSum.Module
import Mathlib.FieldTheory.Separable

/-! On a splitting algebraic closure of characteristic zero the order of the
deck generator and its rational trace suffice to compute each nontrivial
character dimension. No eigenbasis or character decomposition is assumed. -/
public noncomputable section
open Module Module.End Polynomial
namespace DimensionGrowth.Fourier

variable {K V : Type*} [Field K] [CharZero K] [IsAlgClosed K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {p : ℕ} [hp : Fact p.Prime] {ζ : K} (prim : IsPrimitiveRoot ζ p)

include prim in
theorem primeDeckEigenspaceRank (T : Module.End K V) (order : T ^ p = 1)
    (t : ℚ) (trace : LinearMap.trace K V T = t) (j : Fin p) (nontrivial : j ≠ 0) :
    finrank K V = finrank K (T.eigenspace 1) + (p-1) * finrank K (T.eigenspace (ζ^j.val)) := by
  classical
  let W (i : Fin p) := T.eigenspace (ζ ^ i.val)
  have sep := Polynomial.separable_X_pow_sub_C (1:K) (n:=p) (Nat.cast_ne_zero.mpr hp.out.ne_zero) one_ne_zero
  have semi : T.IsSemisimple := Module.End.isSemisimple_of_squarefree_aeval_eq_zero sep.squarefree
    (by simp [order])
  have span : (⨆ i, W i) = ⊤ := by
    apply top_unique
    rw [←semi.iSup_eigenspace_eq_top]
    apply iSup_le
    intro μ
    by_cases h : T.HasEigenvalue μ
    · obtain ⟨v,hv⟩ := h.exists_hasEigenvector
      have hμ : μ^p = 1 := smul_left_injective (R := K) hv.2 (by simp [←hv.pow_apply,order])
      obtain ⟨i,hi,e⟩ := prim.eq_pow_of_pow_eq_one hμ
      exact e ▸ le_iSup W (⟨i,hi⟩ : Fin p)
    · have eq : T.eigenspace μ = ⊥ := by simpa [hasEigenvalue_iff] using h
      rw [eq]
      exact bot_le
  have independent : iSupIndep W := T.eigenspaces_iSupIndep.comp
    (fun i j eq ↦ Fin.ext (prim.pow_inj i.isLt j.isLt eq))
  have internal := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top W).mpr ⟨independent,span⟩
  let idx := (i : Fin p) × Fin (finrank K (W i))
  let b : Basis idx K V := internal.collectedBasis (fun i ↦ finBasis K (W i))
  have eval (a : idx) : T (b a) = ζ^a.1.val • b a :=
    mem_eigenspace_iff.mp (internal.collectedBasis_mem _ a)
  have dims (i : Fin p) : Nat.card {a : idx // a.1 = i} = finrank K (W i) := by
    let e : {a : idx // a.1 = i} ≃ Fin (finrank K (W i)) := {
      toFun := fun a ↦ a.property ▸ a.val.2
      invFun := fun n ↦ ⟨⟨i,n⟩,rfl⟩
      left_inv := by rintro ⟨⟨i,n⟩,rfl⟩; rfl
      right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e,Nat.card_fin]
  have h := primeDeckEigenbasisRank prim T b (fun a : idx ↦ a.1) eval t trace j nontrivial
  rw [←Module.finrank_eq_card_basis b,dims,dims] at h
  have first : W 0 = T.eigenspace 1 := by
    change T.eigenspace (ζ^(0 : Fin p).val) = _
    rw [Fin.val_zero,pow_zero]
  rwa [first] at h

end DimensionGrowth.Fourier
