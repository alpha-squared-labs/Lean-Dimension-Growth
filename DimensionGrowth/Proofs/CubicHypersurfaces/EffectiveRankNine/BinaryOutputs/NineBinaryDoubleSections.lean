/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineBinarySlopeResidual
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! A hyperplane section with a repeated common scalar is tangent along
the base of the pencil. One nonsingular witness on the base determines
the tangent hyperplane, even if the witness only exists over the algebraic
closure. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

def binaryDoubleSections {k : Type} [Field k] {n : ℕ} (F : Poly k n) (S : Submodule k (Vec k n)) :
    Set (Submodule k (Vec k n)) :=
  {H | finrank k H+1=n ∧ S≤H ∧ ∀ z∈S,eval z F=0 ∧ ∀ v∈H,dot v (gradientAt F z)=0}

/-- Divisibility of the actual hyperplane restriction by the square of
its scalar coordinate implies tangency along the entire common base. -/
theorem binaryDoubleSections_of_square {k : Type} [Field k] {m n : ℕ} (F : Poly k n)
    (S : Submodule k (Vec k n)) (E : Vec k m →ₗ[k] Vec k n) (s : Fin m)
    (hyper : finrank k (LinearMap.range E)+1=n) (inside : S≤LinearMap.range E)
    (van : ∀ u,E u∈S → u s=0) (twice : X s^2∣linearPullback E F) :
    LinearMap.range E ∈ binaryDoubleSections F S := by
  obtain ⟨R,eq⟩ := twice
  refine ⟨hyper,inside,?_⟩
  intro z hz
  obtain ⟨u,eu⟩ := inside hz
  have su := van u (eu ▸ hz)
  have singular : u∈singularCone (linearPullback E F) := by
    rw [eq]
    refine ⟨by simp [su],?_⟩
    intro i
    simp [pow_two,su]
  exact eu ▸ (singular_linearPullback_iff E F u).mp singular

/-- If the common base has greater dimension than the singular locus,
at most one hyperplane of the pencil can have a repeated scalar. -/
theorem binaryDoubleSections_subsingleton {k : Type} [Field k] [Infinite k] {n : ℕ} (F : Poly k n)
    (S : Submodule k (Vec k n)) (dim : affineDim (singularCone F)<(finrank k S : WithBot ℕ∞)) :
    (binaryDoubleSections F S).Subsingleton := by
  classical
  obtain ⟨z,mem,out⟩ : ∃ z∈S,z∉singularCone F := by
    by_contra! all
    have le := affineDim_mono (show (S : Set (Vec k n))⊆singularCone F from all)
    rw [subspace_affineDim] at le
    exact dim.not_ge le
  intro H hH J hJ
  have zero := (hH.2.2 z mem).1
  have nz : gradientAt F z≠0 := fun eq ↦ out ⟨zero,fun i ↦ congrFun eq i⟩
  let N := (dotProductEquiv k _ (gradientAt F z)).ker
  have cod := (dotProductEquiv k _ (gradientAt F z)).finrank_ker_add_one_of_ne_zero
    ((dotProductEquiv k _).map_ne_zero_iff.mpr nz)
  rw [finrank_fin_fun] at cod
  have unique (W : Submodule k (Vec k n)) (hW : W∈binaryDoubleSections F S) : W=N := by
    apply Submodule.eq_of_le_of_finrank_eq
    · intro v hv
      change gradientAt F z ⬝ᵥ v=0
      exact (dotProduct_comm ..).trans ((hW.2.2 z mem).2 v hv)
    · have rank := hW.1
      change finrank k W=finrank k (dotProductEquiv k _ (gradientAt F z)).ker
      omega
  exact (unique H hH).trans (unique J hJ).symm

/-- In the nine-coordinate arithmetic quotient the two light coordinates
have a seven-dimensional common kernel; its tangent exception is unique
already over the algebraic closure. -/
theorem nineBinary_doubleSections {K : Type} [Field K] {F : Poly K 9} (cod : singularCodim F 3)
    (S : Submodule (Alg K) (Vec (Alg K) 9)) (rank : finrank (Alg K) S=7) :
    (binaryDoubleSections (geometric F) S).Subsingleton := by
  obtain ⟨e,d,h⟩ := cod
  have eq : e=5 := by omega
  apply binaryDoubleSections_subsingleton
  rw [d,eq,rank]
  exact_mod_cast (by decide : (5:ℕ)<7)

end DimensionGrowth
