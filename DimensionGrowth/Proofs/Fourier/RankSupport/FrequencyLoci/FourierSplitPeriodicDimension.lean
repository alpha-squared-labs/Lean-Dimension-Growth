/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.DirectSum.Module
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! Dimension of a periodic representation over its original splitting field. -/
public noncomputable section
open Module Polynomial
namespace DimensionGrowth.Fourier

variable {S V : Type*} [Field S] [AddCommGroup V] [Module S V] [FiniteDimensional S V]
    (D : End S V) {p : ℕ} [hp : Fact p.Prime] (per : D^p = 1) {ζ : S} (prim : IsPrimitiveRoot ζ p)

include per prim in
/-- A periodic operator is exhausted by its weights already over the field
containing the primitive root. -/
theorem periodicWeight_finrank_sum :
    finrank S V = ∑ i : Fin p, finrank S (D.eigenspace (ζ^i.val)) := by
  classical
  let W (i : Fin p) := D.eigenspace (ζ^i.val)
  let s := nthRootsFinset p (1:S)
  have cover (t : Finset S) (ht : t ⊆ s) :
      LinearMap.ker (aeval D (∏ x ∈ t, (X - C x))) ≤ ⨆ i, W i := by
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty,map_one]
      exact fun x hx ↦ (show x = 0 from hx) ▸ Submodule.zero_mem _
    | @insert a t fresh ih =>
      have hcop : IsCoprime (X - C a) (∏ x ∈ t, (X - C x)) :=
        IsCoprime.prod_right fun x hx ↦ isCoprime_X_sub_C_of_isUnit_sub
          (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun h ↦ fresh (h ▸ hx)))
      rw [Finset.prod_insert fresh,←sup_ker_aeval_eq_ker_aeval_mul_of_coprime D hcop]
      apply sup_le _ (ih (Finset.insert_subset_iff.mp ht).2)
      have mem : a ∈ nthRootsFinset p (1:S) := (Finset.insert_subset_iff.mp ht).1
      have isRoot : a^p = 1 := (mem_nthRootsFinset hp.out.pos 1).mp mem
      have powers : ∃ i < p, ζ^i = a := prim.eq_pow_of_pow_eq_one isRoot
      obtain ⟨i,hi,eq⟩ := powers
      have ker : LinearMap.ker (aeval D (X - C a)) = D.eigenspace a := by
        rw [End.eigenspace_def]
        simp [Algebra.algebraMap_eq_smul_one]
      rw [ker,←eq]
      exact le_iSup W (⟨i,hi⟩ : Fin p)
  have span : (⨆ i, W i) = ⊤ := by
    have full := cover s (fun _ h ↦ h)
    rw [show (∏ x ∈ s, (X - C x)) = X^p - 1 from (X_pow_sub_one_eq_prod hp.out.pos prim).symm] at full
    simpa [per] using full
  have indep : iSupIndep W := D.eigenspaces_iSupIndep.comp (fun i j h ↦ Fin.ext (prim.pow_inj i.isLt j.isLt h))
  let internal := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top W).mpr ⟨indep,span⟩
  let basis := internal.collectedBasis (fun i ↦ Module.finBasis S (W i))
  simpa only [Fintype.card_sigma,Fintype.card_fin] using Module.finrank_eq_card_basis basis

include per prim in
/-- Equal multiplicities at the nontrivial weights give the exact primitive
rank from the total rank and the invariant rank. -/
theorem periodicWeight_dimension (same : ∀ i : Fin p, i ≠ 0 →
    finrank S (D.eigenspace (ζ^i.val)) = finrank S (D.eigenspace ζ)) :
    finrank S V = finrank S (D.eigenspace 1) + (p-1)*finrank S (D.eigenspace ζ) := by
  classical
  let d (i : Fin p) := finrank S (D.eigenspace (ζ^i.val))
  have del := Finset.sum_erase_add (s:=Finset.univ) d (Finset.mem_univ (0 : Fin p))
  have eq : ∑ i ∈ Finset.univ.erase (0 : Fin p), d i = (p-1)*finrank S (D.eigenspace ζ) := by
    calc
      _ = ∑ _i ∈ Finset.univ.erase (0 : Fin p), finrank S (D.eigenspace ζ) :=
        Finset.sum_congr rfl (fun i hi ↦ same i (Finset.mem_erase.mp hi).1)
      _ = _ := by simp [Finset.card_erase_of_mem]
  rw [eq,show d 0 = finrank S (D.eigenspace 1) by change finrank S (D.eigenspace (ζ^0)) = _; rw [pow_zero]] at del
  exact (periodicWeight_finrank_sum D per prim).trans (del.symm.trans (Nat.add_comm _ _))
end DimensionGrowth.Fourier
