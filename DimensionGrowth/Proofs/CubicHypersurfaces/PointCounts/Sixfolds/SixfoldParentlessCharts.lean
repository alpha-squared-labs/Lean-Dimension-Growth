/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sixfolds.SixfoldFamilyDimension
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane
import TauCeti.Algebra.MvPolynomial.Degrees

/-! Bounded charts for the spaces in a point fibre which have no geometric
parent. At a good point there are at most six parents. For each of them,
one of the four rows and one of its three quotient coordinates witness
noncontainment. These tests are linear in the original chart parameters. -/

public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

variable {k : Type} [Field k]
private abbrev Pivot := Fin 4 ⊕ Fin 4 ≃ Fin 8

private def rowCoords (e : Pivot) (u : Vec k 4) : Fin 8 → Poly k 16 :=
  Sum.elim (C ∘ u) (fun j ↦ ∑ i, C (u i) * X (finProdFinEquiv (i,j))) ∘ e.symm

private theorem rowCoords_eval (e : Pivot) (u : Vec k 4) (W : Vec k 16) (j : Fin 8) :
    eval W (rowCoords e u j) = chartSectionMap e W u j := by
  obtain ⟨j,rfl⟩ := e.surjective j
  cases j <;> simp [rowCoords,chartSectionMap,chartVector,vecMul,dotProduct,entryMatrix]

private theorem rowCoords_degree (e : Pivot) (u : Vec k 4) (j : Fin 8) : (rowCoords e u j).totalDegree ≤ 1 := by
  obtain ⟨j,rfl⟩ := e.surjective j
  cases j with
  | inl j => simp [rowCoords]
  | inr j =>
    simp only [rowCoords,Function.comp_apply,Equiv.symm_apply_apply,Sum.elim_inr]
    exact totalDegree_finsetSum_le fun _ _ ↦ (totalDegree_mul ..).trans (by simp)

private def pointTest (e : Pivot) (x : Vec k 8) (j : Fin 4) : Poly k 16 :=
  (∑ i : Fin 4, C (x (e (.inl i))) * X (finProdFinEquiv (i,j))) - C (x (e (.inr j)))

private def cubicTest (e : Pivot) (F : Poly k 8) (u : Fin 4 → Fin 4) : Poly k 16 :=
  aeval (rowCoords e (fun i ↦ ((u i).val : k))) F

private theorem cubicTest_eval (e : Pivot) (F : Poly k 8) (u : Fin 4 → Fin 4) (W : Vec k 16) :
    eval W (cubicTest e F u) = eval (chartSectionMap e W (fun i ↦ ((u i).val : k))) F := by
  change aeval (R := k) W (aeval _ F) = _
  rw [comp_aeval_apply,MvPolynomial.aeval_eq_eval]
  exact congrArg (fun v ↦ eval v F) (funext (rowCoords_eval e _ W))

private def parentTest (e : Pivot) (q : Vec k 8 →ₗ[k] Vec k 3) (p : Fin 4 × Fin 3) : Poly k 16 :=
  ∑ j, C (q.toMatrix' p.2 j) * rowCoords e (Pi.basisFun k (Fin 4) p.1) j

private theorem parentTest_eval (e : Pivot) (q : Vec k 8 →ₗ[k] Vec k 3) (p : Fin 4 × Fin 3) (W : Vec k 16) :
    eval W (parentTest e q p) = q (chartSectionMap e W (Pi.basisFun k (Fin 4) p.1)) p.2 := by
  rw [← q.toMatrix'_mulVec]
  simp only [parentTest,map_sum,map_mul,eval_C,rowCoords_eval,mulVec,dotProduct]

private def parentlessChart {ι : Type} [Fintype ι] (e : Pivot) (F : Poly k 8) (x : Vec k 8)
    (q : ι → Vec k 8 →ₗ[k] Vec k 3) (p : ι → Fin 4 × Fin 3) : Chart k 16 :=
  ⟨List.ofFn (pointTest e x) ++ Finset.univ.toList.map (cubicTest e F),
    Finset.univ.toList.map (fun i ↦ parentTest e (q i) (p i))⟩

private theorem parentlessChart_bounded {ι : Type} [Fintype ι] (size : Fintype.card ι ≤ 6)
    (e : Pivot) {F : Poly k 8} (hom : F.IsHomogeneous 3) (x : Vec k 8)
    (q : ι → Vec k 8 →ₗ[k] Vec k 3) (p : ι → Fin 4 × Fin 3) : (parentlessChart e F x q p).bounded 300 := by
  refine ⟨by simp [parentlessChart]; omega,?_⟩
  intro f hf
  simp only [parentlessChart,List.mem_append,List.mem_ofFn,List.mem_map,Finset.mem_toList,
    Finset.mem_univ,true_and] at hf
  rcases hf with (⟨j,rfl⟩ | ⟨u,rfl⟩) | ⟨i,rfl⟩
  · exact (totalDegree_sub ..).trans (max_le (totalDegree_finsetSum_le fun _ _ ↦
      (totalDegree_mul ..).trans (by simp)) (by simp))
  · exact (totalDegree_aeval_le (D := 1) F (fun i _ ↦ rowCoords_degree e _ i)).trans (by
      have h := hom.totalDegree_le; omega)
  · exact totalDegree_finsetSum_le fun j _ ↦ (totalDegree_mul ..).trans (by
      simpa only [totalDegree_C,zero_add] using (rowCoords_degree e (Pi.basisFun k (Fin 4) (p i).1) j).trans (by decide : 1 ≤ 300))

private theorem parentlessChart_mem [CharZero k] {ι : Type} [Fintype ι] (e : Pivot) {F : Poly k 8}
    (hom : F.IsHomogeneous 3) (x : Vec k 8) (q : ι → Vec k 8 →ₗ[k] Vec k 3)
    (p : ι → Fin 4 × Fin 3) (W : Vec k 16) :
    W ∈ (parentlessChart e F x q p).carrier ↔ x ∈ chartSection e W ∧
      (∀ z ∈ chartSection e W, eval z F = 0) ∧
      ∀ i, q i (chartSectionMap e W (Pi.basisFun k (Fin 4) (p i).1)) (p i).2 ≠ 0 := by
  have atPoint : (∀ j, eval W (pointTest e x j) = 0) ↔ x ∈ chartSection e W := by
    simp [pointTest,chartSection,sub_eq_zero]
  have onCubic : (∀ u, eval W (cubicTest e F u) = 0) ↔ ∀ z ∈ chartSection e W, eval z F = 0 := by
    simp only [cubicTest_eval]
    constructor
    · intro grid
      let J := chartSectionMap e W
      have zero : linearPullback J F = 0 := by
        by_contra ne
        obtain ⟨u,hit⟩ := boundedPolynomialValue _ ne (homogeneous_linearPullback J hom).totalDegree_le
        exact hit ((eval_linearPullback ..).trans (grid u))
      intro z hz
      obtain ⟨v,rfl⟩ := (chartSectionMap_range e W).ge hz
      rw [← eval_linearPullback,show linearPullback (chartSectionMap e W) F = 0 from zero,map_zero]
    · exact fun van u ↦ van _ (chartVector_mem e W _)
  simp only [parentlessChart,Chart.carrier,Set.mem_ofPred_eq,List.forall_mem_append,List.forall_mem_ofFn_iff,
    List.forall_mem_map,Finset.mem_toList,Finset.mem_univ,true_implies,atPoint,onCubic,parentTest_eval,and_assoc]

/-- On every pivot chart, the parentless part of a good fibre lies on
a constructible parameter curve of uniformly bounded complexity. -/
theorem sixfold_parentless_chartCover :
    ∃ b : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
      (F : Poly k 8) (x : Vec k 8), F.IsHomogeneous 3 →
      (cubicCodimThreeThrough F x).Finite → (cubicCodimThreeThrough F x).ncard ≤ 6 →
      dimAtMost (cubicDirectionCone F x) 5 → ∀ e : Fin 4 ⊕ Fin 4 ≃ Fin 8,
      ∃ Z : Set (Vec k 16), complexity Z b ∧ dimAtMost Z 1 ∧ ∀ W : Vec k 16,
        x ∈ chartSection e W → (∀ z ∈ chartSection e W, eval z F = 0) →
        (¬∃ P : Submodule k (Vec k 8), finrank k P = 5 ∧ (∀ z ∈ P, eval z F = 0) ∧
          LinearMap.range (chartSectionMap e W) ≤ P) → W ∈ Z := by
  classical
  refine ⟨12^6+300,?_⟩
  intro k _ _ _ F x hom finite cap dim e
  let parents := cubicCodimThreeThrough F x
  let _ := finite.fintype
  have six : Fintype.card parents ≤ 6 := by simpa only [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq] using cap
  have quotient (P : parents) : ∃ q : Vec k 8 →ₗ[k] Vec k 3, ∀ z, q z = 0 ↔ z ∈ P.val := by
    have rank := P.val.finrank_quotient_add_finrank
    rw [finrank_fin_fun,show finrank k P.val = 5 from P.property.1] at rank
    change finrank k (Vec k 8 ⧸ P.val) + 5 = 8 at rank
    let E := (finBasisOfFinrankEq k (Vec k 8 ⧸ P.val) (show finrank k (Vec k 8 ⧸ P.val) = 3 by omega)).equivFun
    exact ⟨E.toLinearMap.comp P.val.mkQ,fun z ↦ E.map_eq_zero_iff.trans (Submodule.Quotient.mk_eq_zero P.val)⟩
  choose q kernel using quotient
  let A := parents → Fin 4 × Fin 3
  let order := (Fintype.equivFin A).symm
  let U (i : Fin (Fintype.card A)) := parentlessChart e F x q (order i)
  have nA : Fintype.card A ≤ 12^6 := by
    simpa [A,Fintype.card_fun] using Nat.pow_le_pow_right (by decide : 0 < 12) six
  refine ⟨⋃ i, (U i).carrier,⟨by decide,List.ofFn U,by simpa using nA.trans (Nat.le_add_right _ 300),?_,by ext; simp⟩,?_,?_⟩
  · intro V hV
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hV
    have h := parentlessChart_bounded six e hom x q (order i)
    exact ⟨h.1.trans (by decide),fun f hf ↦ (h.2 f hf).trans (by decide)⟩
  · apply dimAtMost_iUnion_fin
    intro i
    apply parentlessChart_dimension (U i) e hom (cubicDirectionCone F x) dim
    intro W hW
    obtain ⟨through,van,hit⟩ := (parentlessChart_mem e hom x q (order i) W).mp hW
    let J := chartSectionMap e W
    have vr : ∀ z ∈ LinearMap.range J, eval z F = 0 := fun z hz ↦ van z ((chartSectionMap_range e W).le hz)
    have mem : x ∈ LinearMap.range J := (chartSectionMap_range e W).ge through
    refine ⟨(chartSectionMap_range e W) ▸ containedSpace_subset_directionCone vr mem,van,?_⟩
    rintro ⟨P,rk,zero,inside⟩
    let j : parents := ⟨P,rk,inside mem,zero⟩
    exact hit j (congrFun ((kernel j _).mpr (inside (LinearMap.mem_range_self J _))) _)
  · intro W through van noParent
    let J := chartSectionMap e W
    have choice (P : parents) : ∃ p : Fin 4 × Fin 3, q P (J (Pi.basisFun k (Fin 4) p.1)) p.2 ≠ 0 := by
      by_contra! zero
      apply noParent ⟨P.val,P.property.1,P.property.2.2,?_⟩
      exact chartRange_le_of_basis e W P.val (fun i ↦ (kernel P _).mp (funext fun j ↦ zero (i,j)))
    choose p hp using choice
    apply Set.mem_iUnion.mpr
    refine ⟨order.symm p,?_⟩
    exact (parentlessChart_mem e hom x q _ W).mpr ⟨through,van,by simpa [order] using hp⟩

end DimensionGrowth
