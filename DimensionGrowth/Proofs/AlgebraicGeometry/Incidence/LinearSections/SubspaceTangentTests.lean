/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.TangentCubicPlanes
public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.LargeFibres
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.SectionPlanePoints
import TauCeti.Algebra.MvPolynomial.PDeriv

/-! Tangent tests for a possibly nonreduced equation on a family of
linear spaces. Differentiating until the first derivative which does not
vanish identically on a member avoids any generic smoothness assumption
on the equations chosen for the sweep. -/

@[expose] public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

variable {k : Type} [Field k]

/-- A finite list works on every nonempty subset of the given zero locus.
Each test consists of a polynomial vanishing on that subset and a partial
derivative which is nonzero somewhere on it. -/
theorem finiteTangentTests [CharZero k] {m : ℕ} (P : Poly k m) (nz : P ≠ 0) :
    ∃ T : Finset (Poly k m × Fin m), ∀ S : Set (Vec k m), S.Nonempty →
      (∀ z ∈ S, eval z P = 0) → ∃ t ∈ T, (∀ z ∈ S, eval z t.1 = 0) ∧
        ∃ z ∈ S, eval z (pderiv t.2 t.1) ≠ 0 := by
  classical
  by_cases allZero : ∀ i, pderiv i P = 0
  · refine ⟨∅,?_⟩
    intro S ⟨z,hz⟩ vanish
    have eq := eq_C_constantCoeff_of_forall_pderiv_eq_zero allZero
    have value := vanish z hz
    rw [eq,eval_C] at value
    exact (nz (eq.trans (by rw [value,map_zero]))).elim
  push Not at allZero
  obtain ⟨i,hi⟩ := allZero
  have pos : 0 < P.totalDegree := by
    by_contra! zero
    have eq := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero zero)
    exact hi (by rw [eq,pderiv_C])
  have smaller : (pderiv i P).totalDegree < P.totalDegree := (totalDegree_pderiv_le ..).trans_lt (by omega)
  obtain ⟨T,tests⟩ := finiteTangentTests (pderiv i P) hi
  refine ⟨insert (P,i) T,?_⟩
  intro S nonempty vanish
  by_cases zero : ∀ z ∈ S, eval z (pderiv i P) = 0
  · obtain ⟨t,ht,van,hit⟩ := tests S nonempty zero
    exact ⟨t,Finset.mem_insert_of_mem ht,van,hit⟩
  · push Not at zero
    exact ⟨(P,i),Finset.mem_insert_self ..,vanish,zero⟩
termination_by P.totalDegree

/-- All selected-coordinate tangents are imposed simultaneously. -/
def coordinateTangent {m n : ℕ} (g : (Fin m → Fin n) → Vec k m) : Submodule k (Vec k n) where
  carrier := {v | ∀ a, dot (v ∘ a) (g a) = 0}
  zero_mem' := fun a ↦ by simp [dot]
  add_mem' := by
    intro u v hu hv a
    exact (add_dotProduct (u ∘ a) (v ∘ a) (g a)).trans (by
      change dot (u ∘ a) (g a) + dot (v ∘ a) (g a) = 0
      rw [hu a,hv a,add_zero])
  smul_mem' := by
    intro t v hv a
    exact (smul_dotProduct t (v ∘ a) (g a)).trans (by
      change t • dot (v ∘ a) (g a) = 0
      rw [hv a,smul_zero])

theorem coordinateTangent_rank [Infinite k] {d n : ℕ} (g : (Fin (d+1) → Fin n) → Vec k (d+1))
    (nonzero : ∀ a, g a ≠ 0) : finrank k (coordinateTangent g) ≤ d := by
  have dim := dimAtMost_of_coordinate_equations (d := d) (coordinateTangent g : Set (Vec k n)) (fun a ↦ by
    refine ⟨linForm (g a),?_,fun v hv ↦ ?_⟩
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp (nonzero a)
      intro zero
      apply hi
      have val := congrArg (eval (Pi.single i (1:k))) zero
      simpa [linForm, Pi.single_apply,mul_ite] using val
    · simpa only [linForm,map_sum,map_mul,eval_C,eval_X,dot,mul_comm] using (hv a))
  have le := affineDim_le_of_dimAtMost dim
  rw [subspace_affineDim] at le
  exact_mod_cast le

/-- A relation on selected coordinates of W gives an equation on the
original tangent directions at every point of W. -/
theorem coordinateTangent_vanishes [Infinite k] {m n : ℕ} (W : Submodule k (Vec k n))
    (a : Fin m → Fin n) (Q : Poly k m) (van : ∀ z ∈ W, eval (z ∘ a) Q = 0)
    {v y : Vec k n} (hv : v ∈ W) (hy : y ∈ W) : dot (v ∘ a) (gradientAt Q (y ∘ a)) = 0 := by
  let L : Vec k n →ₗ[k] Vec k m := LinearMap.funLeft k k a
  have h : ∀ z ∈ W.map L, eval z Q = 0 := by rintro _ ⟨z,hz,rfl⟩; exact van z hz
  exact (eval_polar_eq_dot_gradient ..).symm.trans (polar_vanishes_on_subspace h ⟨v,hv,rfl⟩ _ ⟨y,hy,rfl⟩)

/-- Linear components in a tangent space one rank larger form a finite set once all members of a contained parent are excluded. -/
theorem parentlessLinearComponents_finite [Infinite k] {n t : ℕ} {F : Poly k n} (hom : F.IsHomogeneous 3)
    (L : Submodule k (Vec k n)) (rank : finrank k L ≤ t+2) :
    {W : Submodule k (Vec k n) | finrank k W = t+1 ∧ W ≤ L ∧ (∀ y ∈ W, eval y F = 0) ∧
      ¬∃ P : Submodule k (Vec k n), finrank k P = t+2 ∧ (∀ y ∈ P, eval y F = 0) ∧ W ≤ P}.Finite := by
  by_cases small : finrank k L ≤ t+1
  · apply (Set.finite_singleton L).subset
    intro W hw
    exact Submodule.eq_of_le_of_finrank_le hw.2.1 (small.trans hw.1.ge)
  have eq : finrank k L = t+2 := by omega
  by_cases zero : ∀ y ∈ L, eval y F = 0
  · apply Set.finite_empty.subset
    exact fun W hw ↦ (hw.2.2.2 ⟨L,eq,zero,hw.2.1⟩).elim
  push Not at zero
  exact (sectionLinearComponents_count F hom L t eq zero).1.subset (fun W hw ↦ ⟨hw.1,hw.2.1,hw.2.2.1⟩)

/-- In a tangent space of rank at most five, the rank-four members without
a geometric parent form a finite set, including on a reducible restriction. -/
theorem parentlessSpaces_in_tangent [Infinite k] {F : Poly k 8} (hom : F.IsHomogeneous 3)
    (L : Submodule k (Vec k 8)) (rank : finrank k L ≤ 5) :
    {W : Submodule k (Vec k 8) | finrank k W = 4 ∧ W ≤ L ∧ (∀ y ∈ W, eval y F = 0) ∧
      ¬∃ P : Submodule k (Vec k 8), finrank k P = 5 ∧ (∀ y ∈ P, eval y F = 0) ∧ W ≤ P}.Finite :=
  parentlessLinearComponents_finite (t := 3) hom L rank

end DimensionGrowth
