/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantRankTwoLeading
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantRankTwoSandwich
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.RankLoci.DeterminantRankOnePencils
import DimensionGrowth.Proofs.AlgebraicGeometry.AffineGeometry.Coordinates.AffineCylinderCoordinates
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantOneSidedTrace
public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.Equations.DeterminantOneSidedIncidence
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus

/-! Dimensions of frequency lifts under right multiplication by a
rank-two displacement and under the quotient by the trace normal. -/

public noncomputable section
open Matrix Module
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k]

theorem determinantLinearPreimage_dimension {n m d : ℕ} (P : Vec k n →ₗ[k] Vec k m)
    (T : Set (Vec k m)) (dim : dimAtMost T d) :
    dimAtMost (P ⁻¹' T) (d+finrank k P.ker : ℕ) := by
  let B := (finBasis k P.range).equivFun
  let q := B.toLinearMap.comp P.rangeRestrict
  let D := P.range.subtype.comp B.symm.toLinearMap
  have injective : Function.Injective D := P.range.subtype_injective.comp B.symm.injective
  obtain ⟨I,left⟩ := D.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr injective)
  have restricted := linearImage_dimension_le T (D ⁻¹' T) D I (fun _ hx ↦ hx) (fun x _ ↦ DFunLike.congr_fun left x)
  have fact (x : Vec k n) : D (q x)=P x := congrArg Subtype.val (B.symm_apply_apply (P.rangeRestrict x))
  have ker : q.ker=P.ker := by
    ext x
    change q x=0 ↔ P x=0
    rw [←fact]
    exact ⟨fun eq ↦ by rw [eq,map_zero],(map_eq_zero_iff D injective).mp⟩
  have eq : P ⁻¹' T=q ⁻¹' (D ⁻¹' T) := Set.ext fun x ↦ by change P x∈T ↔ D (q x)∈T; rw [fact]
  apply dimAtMost_of_affineDim_le
  rw [eq,affineDim_surjection_preimage q (B.surjective.comp P.surjective_rangeRestrict),ker,Nat.cast_add]
  exact add_le_add (restricted.trans (affineDim_le_of_dimAtMost dim)) le_rfl

theorem determinantCoset_quotientDimension {d : ℕ} (L : Mat k 3 →ₗ[k] Vec k 8) (onto : Function.Surjective L)
    (S : Set (Vec k 8)) (Z : Set (Vec k 9)) (dim : dimAtMost Z (d+1 : ℕ))
    (inc : ∀ B : Mat k 3, L B∈S → (ternaryMatrixFrame k).symm B∈Z) : dimAtMost S d := by
  let K := ternaryMatrixFrame k
  let J := L.comp K.toLinearMap
  have full : Function.Surjective J := onto.comp K.surjective
  have rank := J.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr full,finrank_top,finrank_fin_fun,finrank_fin_fun] at rank
  have ker : finrank k J.ker=1 := by omega
  have sub : J ⁻¹' S⊆Z := fun x hx ↦ K.symm_apply_apply x ▸ inc (K x) hx
  have small := (affineDim_mono sub).trans (affineDim_le_of_dimAtMost dim)
  rw [affineDim_surjection_preimage J full S,ker,Nat.cast_one] at small
  have coarse : dimAtMost S 8 := dimAtMost_of_affineDim_le _
    ((affineDim_mono (Set.subset_univ S)).trans (affineDim_univ 8).le)
  rcases coarse with empty|⟨s,actual,_⟩
  · exact Or.inl empty
  rw [actual] at small
  have le : s+1≤d+1 := by exact_mod_cast small
  exact Or.inr ⟨s,actual,by exact_mod_cast (Nat.le_of_succ_le_succ le)⟩

theorem determinantRankTwo_productLifts {d : ℕ} (H : Mat k 3) (rank : H.rank=2)
    (T : Set (Vec k 9)) (dim : dimAtMost T d) :
    dimAtMost {a : Vec k 9 | (ternaryMatrixFrame k).symm (ternaryMatrixFrame k a*H)∈T} (d+3 : ℕ) := by
  let K := ternaryMatrixFrame k
  let P := K.symm.toLinearMap.comp ((LinearMap.mulRight k H).comp K.toLinearMap)
  have kernel : P.ker=(matrixRightAnnihilator H).comap K.toLinearMap := by
    ext a
    change K.symm (K a*H)=0 ↔ K a∈matrixRightAnnihilator H
    rw [mem_matrixRightAnnihilator,K.symm.map_eq_zero_iff]
  have hker : finrank k P.ker=3 := by
    rw [kernel,Submodule.comap_equiv_eq_map_symm,LinearEquiv.finrank_map_eq]
    unfold matrixRightAnnihilator
    rw [Submodule.comap_equiv_eq_map_symm,LinearEquiv.finrank_map_eq,matrixLeftAnnihilator_finrank,rank_transpose,rank]
  have bound := determinantLinearPreimage_dimension P T dim
  rw [hker] at bound
  exact bound

/-- A single rank-at-most-one, trace-zero product at rank-two displacement
leaves at most six frequency parameters before taking the quotient. -/
theorem determinantRankTwo_lowFibre (H : Mat k 3) (rank : H.rank=2) :
    dimAtMost {a : Vec k 9 | ((ternaryMatrixFrame k a)*H).rank≤1 ∧ ((ternaryMatrixFrame k a)*H).trace=0} 6 := by
  let K := ternaryMatrixFrame k
  let tr := (transposeLinearEquiv (Fin 3) (Fin 3) k k).toLinearMap
  let W := Hᵀ.mulVecLin.range
  let W₀ : Submodule k (Vec k 9) := ⊥
  let Z := (K.symm.toLinearMap.comp tr) '' {M : Mat k 3 | M.rank=1 ∧ (∀ b,M.col b∈W) ∧ M.trace=0}
  have plane : finrank k W≤2 := (Hᵀ.finrank_range_mulVecLin.trans (H.rank_transpose.trans rank)).le
  have d₀ : dimAtMost (W₀ : Set (Vec k 9)) 3 := Or.inr ⟨_,subspace_affineDim W₀,by simp [W₀]⟩
  have dim : dimAtMost (Z∪W₀) 3 := dimAtMost_union (determinantRankOne_planeTrace W plane _) d₀
  apply dimAtMost_subset _ (determinantRankTwo_productLifts (d:=3) H rank _ dim)
  rintro a ⟨low,trace⟩
  let M := K a*H
  by_cases zero : M=0
  · exact Or.inr (by change K.symm M∈W₀; simp [zero,W₀])
  have one : M.rank=1 := by
    by_contra other
    exact zero ((determinantFrame_rankLtOne M).mp (by change M.rank≤1 at low; omega))
  refine Or.inl ⟨Mᵀ,⟨M.rank_transpose.trans one,?_,M.trace_transpose.trans trace⟩,?_⟩
  · intro b
    change (K a*H)ᵀ.col b∈Hᵀ.mulVecLin.range
    rw [transpose_mul]
    exact ⟨(K a)ᵀ.col b,rfl⟩
  · exact congrArg K.symm M.transpose_transpose

end DimensionGrowth
