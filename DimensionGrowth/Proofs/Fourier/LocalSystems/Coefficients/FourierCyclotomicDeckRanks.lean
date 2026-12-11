/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierPrimeDeckEigenspaces
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-! Primitive characters of equal order occur with equal multiplicity in a
periodic characteristic-zero action whose characteristic polynomial is rational. -/
public noncomputable section
open Module Polynomial IntermediateField
namespace DimensionGrowth.Fourier
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Over any characteristic-zero field, primitive roots of the same order
have the same multiplicity in a rational polynomial. -/
theorem primitive_rootMultiplicity_eq {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (hn : 0 < n) {x y : K} (hx : IsPrimitiveRoot x n) (hy : IsPrimitiveRoot y n)
    (P : ℚ[X]) : (P.map (algebraMap ℚ K)).rootMultiplicity x =
      (P.map (algebraMap ℚ K)).rootMultiplicity y := by
  have ix : IsIntegral ℚ x := (hx.isIntegral hn).tower_top
  have iy : IsIntegral ℚ y := (hy.isIntegral hn).tower_top
  have poly : minpoly ℚ x = minpoly ℚ y :=
    (cyclotomic_eq_minpoly_rat hx hn).symm.trans (cyclotomic_eq_minpoly_rat hy hn)
  have mem : y ∈ (minpoly ℚ x).aroots K := by
    rw [poly,mem_aroots]
    exact ⟨minpoly.ne_zero iy,minpoly.aeval ℚ y⟩
  let j := (algHomAdjoinIntegralEquiv ℚ ix).symm ⟨y,mem⟩
  let z := AdjoinSimple.gen ℚ x
  have value : j z = y := algHomAdjoinIntegralEquiv_symm_apply_gen ℚ ix _
  let A := ℚ⟮x⟯
  let i : A →ₐ[ℚ] K := (ℚ⟮x⟯).val
  have compare (s : A →ₐ[ℚ] K) :
      (P.map (algebraMap ℚ A)).rootMultiplicity z =
        (P.map (algebraMap ℚ K)).rootMultiplicity (s z) := by
    have h := eq_rootMultiplicity_map (p := P.map (algebraMap ℚ A)) s.toRingHom.injective z
    rw [Polynomial.map_map] at h
    have eq : s.toRingHom.comp (algebraMap ℚ A) = algebraMap ℚ K := RingHom.ext s.commutes
    rw [eq] at h
    exact h
  exact (compare i).symm.trans ((compare j).trans (congrArg (fun a : K ↦ (P.map (algebraMap ℚ K)).rootMultiplicity a) value))

/-- Rational characteristic polynomial and finite period give equality on
the actual eigenspaces for every pair of primitive characters of a given order. -/
theorem periodic_eigenspaceRank_eq {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (T : Module.End K V)
    {m n : ℕ} (hm : 0 < m) (order : T^m = 1) (hn : 0 < n)
    {x y : K} (hx : IsPrimitiveRoot x n) (hy : IsPrimitiveRoot y n)
    (P : ℚ[X]) (rational : T.charpoly = P.map (algebraMap ℚ K)) :
    finrank K (T.eigenspace x) = finrank K (T.eigenspace y) := by
  have sep := Polynomial.separable_X_pow_sub_C (1:K) (n:=m) (Nat.cast_ne_zero.mpr hm.ne') one_ne_zero
  have semi : T.IsSemisimple := Module.End.isSemisimple_of_squarefree_aeval_eq_zero sep.squarefree
    (by simp [order])
  have rank (z : K) : finrank K (T.eigenspace z) = T.charpoly.rootMultiplicity z := by
    rw [←(Module.End.isFinitelySemisimple_iff_isSemisimple.mpr semi).maxGenEigenspace_eq_eigenspace,
      LinearMap.finrank_maxGenEigenspace_eq]
  rw [rank,rank,rational]
  exact primitive_rootMultiplicity_eq hn hx hy P
end DimensionGrowth.Fourier
