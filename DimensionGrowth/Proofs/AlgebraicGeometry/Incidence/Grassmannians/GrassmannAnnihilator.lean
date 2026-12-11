/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannIncidence
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Orthogonal complements for the coordinate dot product. This is the
duality between a rational section and its original normal space in the cubic fourfold count. -/

@[expose] public noncomputable section
open Module Matrix
open scoped Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

def coordinateAnnihilator (U : Submodule k (Vec k n)) : Submodule k (Vec k n) :=
  U.dualAnnihilator.comap (dotProductEquiv k (Fin n)).toLinearMap

theorem mem_coordinateAnnihilator (U : Submodule k (Vec k n)) (x : Vec k n) :
    x ∈ coordinateAnnihilator U ↔ ∀ y ∈ U, x ⬝ᵥ y = 0 :=
  U.mem_dualAnnihilator _

theorem coordinateAnnihilator_rank (U : Submodule k (Vec k n)) :
    finrank k U + finrank k (coordinateAnnihilator U) = n := by
  rw [coordinateAnnihilator, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]
  simpa only [finrank_fin_fun] using Subspace.finrank_add_finrank_dualAnnihilator_eq U

theorem coordinateAnnihilator_involutive (U : Submodule k (Vec k n)) :
    coordinateAnnihilator (coordinateAnnihilator U) = U := by
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · intro x hx
    exact (mem_coordinateAnnihilator _ _).mpr fun y hy ↦
      (dotProduct_comm x y).trans ((mem_coordinateAnnihilator U y).mp hy x hx)
  · have := coordinateAnnihilator_rank U
    have := coordinateAnnihilator_rank (coordinateAnnihilator U)
    omega

theorem coordinateAnnihilator_frame {r : ℕ} (A : Matrix (Fin r) (Fin n) k) :
    coordinateAnnihilator (Submodule.span k (Set.range A.row)) = LinearMap.ker A.mulVecLin := by
  ext x
  rw [mem_coordinateAnnihilator]
  constructor
  · intro orth
    exact funext fun i ↦ (dotProduct_comm _ _).trans (orth _ (Submodule.subset_span (Set.mem_range_self i)))
  · intro hx
    let f := dotProductEquiv k (Fin n) x
    have le : Submodule.span k (Set.range A.row) ≤ LinearMap.ker f := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change x ⬝ᵥ A.row i = 0
      exact (dotProduct_comm _ _).trans (congrFun (show A.mulVec x = 0 from hx) i)
    exact fun _ hy ↦ le hy

theorem subspaceBasis_span {r : ℕ} {U : Submodule k (Vec k n)} (b : Basis (Fin r) k U) :
    Submodule.span k (Set.range (fun i ↦ (b i : Vec k n))) = U := by
  have hi : LinearIndependent k (fun i ↦ (b i : Vec k n)) :=
    b.linearIndependent.map' U.subtype U.ker_subtype
  apply Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr ?_)
  · simpa only [finrank_span_eq_card hi] using (finrank_eq_card_basis b).le
  · rintro _ ⟨i, rfl⟩
    exact (b i).property

theorem baseSpace_finrank (U : Submodule k (Vec k n)) :
    finrank (Alg k) (baseSpace U) = finrank k U := by
  let b := finBasis k U
  let z (i : Fin (finrank k U)) := (b i : Vec k n)
  have hi : LinearIndependent k z := b.linearIndependent.map' U.subtype U.ker_subtype
  have ext : LinearIndependent (Alg k) ((Matrix.of z).map (algebraMap k (Alg k))).row :=
    (linearIndependent_algebraMap_comp_iff (v := z) (S := Alg k)).mpr hi
  calc
    _ = finrank (Alg k) (baseSpace (Submodule.span k (Set.range z))) :=
      congrArg (fun V ↦ finrank (Alg k) (baseSpace V)) (subspaceBasis_span b).symm
    _ = _ := by rw [baseSpace_span_frame, finrank_span_eq_card ext, Fintype.card_fin]

theorem baseSpace_coordinateAnnihilator (U : Submodule k (Vec k n)) :
    baseSpace (coordinateAnnihilator U) = coordinateAnnihilator (baseSpace U) := by
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    let φ := algebraMap k (Alg k)
    let f := dotProductEquiv (Alg k) (Fin n) (extendVec φ x)
    have sub : baseSpace U ≤ LinearMap.ker f := by
      apply Submodule.span_le.mpr
      rintro _ ⟨y, hy, rfl⟩
      change (∑ i, φ (x i) * φ (y i)) = 0
      simp only [← map_mul, ← map_sum]
      change φ (x ⬝ᵥ y) = 0
      rw [(mem_coordinateAnnihilator U x).mp hx y hy, map_zero]
    exact (mem_coordinateAnnihilator _ _).mpr fun _ hy ↦ sub hy
  · have h := coordinateAnnihilator_rank (baseSpace U)
    have h' := coordinateAnnihilator_rank U
    rw [baseSpace_finrank] at h ⊢
    omega

/-- Complementary maximal minors give exact equality of the relative
Plücker heights, over every fixed number field. -/
theorem coordinateAnnihilator_height {K : Type} [Field K] [NumberField K] (U : Submodule K (Vec K n)) :
    planeHeight (coordinateAnnihilator U) = planeHeight U := by
  let b := finBasis K U
  let A := Matrix.of fun i ↦ (b i : Vec K n)
  have ind : LinearIndependent K A.row := b.linearIndependent.map' U.subtype U.ker_subtype
  have eq := coordinateAnnihilator_frame A
  rw [show Submodule.span K (Set.range A.row) = U from subspaceBasis_span b] at eq
  exact eq ▸ (commonKernel_planeHeight A ind).trans (planeHeight_eq_minors U b).symm

end DimensionGrowth
