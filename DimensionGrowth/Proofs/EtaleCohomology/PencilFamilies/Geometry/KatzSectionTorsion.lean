/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzHilbertFibreRank
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! Uniform annihilation of base torsion in projective modules over a
Noetherian algebra, and comparison of fibre ranks over a polynomial PID. -/

public noncomputable section

open scoped TensorProduct nonZeroDivisors
open Polynomial

namespace DimensionGrowth.Katz

variable {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [Algebra R S]

/-- The base torsion in a Noetherian algebra forms a finitely generated ideal,
so one nonzero base scalar kills it. -/
private theorem exists_torsion_annihilator [IsNoetherianRing S] :
    ∃ r : R, r ≠ 0 ∧ ∀ x ∈ Submodule.torsion R S, r • x = 0 := by
  classical
  let I : Ideal S :=
    { Submodule.torsion R S with
      smul_mem' := fun s x ⟨a, ha⟩ ↦ ⟨a, by
        change (a : R) • (s * x) = 0
        rw [mul_comm, ← smul_mul_assoc, show (a : R) • x = 0 from ha, zero_mul]⟩ }
  obtain ⟨n, v, hv⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian I)
  have mem (i : Fin n) : v i ∈ Submodule.torsion R S := by
    change v i ∈ I
    rw [← hv]
    exact Submodule.subset_span (Set.mem_range_self i)
  choose a ha using mem
  let r := ∏ i, (a i : R)
  refine ⟨r, Finset.prod_ne_zero_iff.mpr (fun i _ ↦ nonZeroDivisors.coe_ne_zero _), ?_⟩
  let J : Ideal S := Ideal.torsionOf S S (algebraMap R S r)
  have incl : I ≤ J := by
    rw [← hv, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have h : r • v i = 0 := by
      rw [show r = (∏ j ∈ Finset.univ.erase i, (a j : R)) * (a i : R) from
        (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm, mul_smul, show (a i : R) • v i = 0 from ha i, smul_zero]
    simpa [J, Ideal.mem_torsionOf_iff, smul_eq_mul, Algebra.smul_def, mul_comm] using h
  intro x hx
  simpa [J, Ideal.mem_torsionOf_iff, smul_eq_mul, Algebra.smul_def, mul_comm] using incl (show x ∈ I from hx)

theorem finrank_fibre_of_torsion_annihilator [IsPrincipalIdealRing R]
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (r : R) (kill : ∀ x ∈ Submodule.torsion R M, r • x = 0)
    (p : Ideal R) [p.IsPrime] (hr : r ∉ p) :
    Module.finrank p.ResidueField (p.Fiber M) = Module.finrank R (M ⧸ Submodule.torsion R M) := by
  let N := Submodule.torsion R M
  let K := p.ResidueField
  have hK : algebraMap R K r ≠ 0 := fun h ↦ hr (p.algebraMap_residueField_eq_zero.mp h)
  have zero : ∀ z : K ⊗[R] N, z = 0 := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul c x =>
      apply (smul_eq_zero.mp (show algebraMap R K r • (c ⊗ₜ[R] x) = 0 from ?_)).resolve_left hK
      rw [algebraMap_smul]
      have hx : r • x = 0 := Subtype.ext (kill x x.property)
      rw [← TensorProduct.tmul_smul, hx, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  have seq := lTensor_exact K (LinearMap.exact_subtype_mkQ N) N.mkQ_surjective
  have inj : Function.Injective (N.mkQ.baseChange K) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨z, hz⟩ := (seq x).mp hx
    simpa [zero z] using hz.symm
  let e := LinearEquiv.ofBijective (N.mkQ.baseChange K) ⟨inj, LinearMap.baseChange_surjective K N.mkQ_surjective⟩
  exact e.finrank_eq.trans Module.finrank_baseChange

/-- On an affine chart one denominator kills the base torsion in every
projective module over its coordinate ring, simultaneously. -/
theorem exists_projective_torsion_annihilator [IsNoetherianRing S] :
    ∃ r : R, r ≠ 0 ∧ ∀ (M : Type*) [AddCommGroup M] [Module S M] [Module.Projective S M]
      (a : R), a ≠ 0 → ∀ x : M, algebraMap R S a • x = 0 → algebraMap R S r • x = 0 := by
  obtain ⟨r, hr, kill⟩ := exists_torsion_annihilator (R := R) (S := S)
  refine ⟨r, hr, fun M _ _ _ a ha x hx ↦ ?_⟩
  obtain ⟨i, hi⟩ := Module.Projective.out (R := S) (P := M)
  apply hi.injective
  rw [map_smul, map_zero]
  ext y
  have at_y := congrArg (fun w : M →₀ S ↦ w y) (show algebraMap R S a • i x = 0 by
    rw [← map_smul, hx, map_zero])
  simpa [Algebra.smul_def] using kill (i x y) ⟨⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩, by
    simpa [Algebra.smul_def] using at_y⟩

end DimensionGrowth.Katz
