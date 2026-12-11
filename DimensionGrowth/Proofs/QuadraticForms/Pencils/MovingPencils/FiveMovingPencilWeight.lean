/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.MovingPencils.MovingPencilWeightedCoordinates
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.CodimensionTwoMovingBlocks

/-! The unconditional five-halves weight bound for both rank-five
moving pencil blocks, in the original essential quotient coordinates. -/

public noncomputable section
open Module Submodule Matrix
namespace DimensionGrowth.Pencil

variable {k : Type} [Field k] {e s f : ℕ}

private theorem weightedResidual {P : Pencil k 6} {W D : Submodule k (Vec k 6)} {w : Vec ℝ 8}
    (C : WeightedCoordinates P W D e s f w) (p : Vec k 2) (rad : restrictedMatrixRadical (P.matrix p) D=W) :
    s*min (C.u 0) (C.u 1)+2*(∑ i,C.d i)≤s := by
  let B : Matrix (Fin 6) (Fin s) k := (Matrix.of C.x)ᵀ
  have inj : Function.Injective B.mulVecLin := Matrix.mulVec_injective_iff.mpr C.residualIndependent
  have span : B.mulVecLin.range=Submodule.span k (Set.range C.x) := B.range_mulVecLin
  have sym : (P.matrix p).IsSymm := (P.sym₀.smul _).add (P.sym₁.smul _)
  have reg := residualComplement_det (P.matrix p) sym D W rad B inj (span.symm ▸ C.residualSpan)
    (span.symm ▸ C.residualDisjoint)
  rw [Matrix.mul_assoc] at reg
  exact P.residualBlock_weight C.t (binaryNormalBasis_det _ C.normalIndependent) p C.x C.u C.d reg C.residualWeight

private theorem oneMovingWeight {P : Pencil k 6} {W A : Submodule k (Vec k 6)} {w : Vec ℝ 8}
    (C : WeightedCoordinates P W (coordinateAnnihilator A) 1 3 2 w) (p : Vec k 2)
    (rad : restrictedMatrixRadical (P.matrix p) (coordinateAnnihilator A)=W)
    (image : ∀ t : Vec k 2,t≠0 → W.map (P.matrix t).mulVecLin=A) (common : P.commonRadical=⊥) :
    (∑ i,w i)-Finset.univ.sup' Finset.univ_nonempty w≤5/2 := by
  obtain ⟨rows,_,_⟩ := P.crossCoordinateRows W A image common C.t C.normalIndependent C.z C.crossIndependent
    C.crossDisjoint (by rw [sup_comm]; exact C.crossSpan) C.b
  let H (i : Fin 2) (l : Fin 2) := C.z 0 ⬝ᵥ (P.matrix (C.t i)) *ᵥ (C.b l : Vec k 6)
  have reg := weightedResidual C p rad
  have bound := oneCrossBlock_weight H (fun i ↦ (rows i).ne_zero (0 : Fin 1)) C.u C.a (C.h 0) _ C.d
    (fun i l ↦ C.crossWeight i 0 l) C.radicalBound C.normalNonneg (by simpa only [Nat.cast_ofNat] using reg)
  rw [C.totalWeight,Fin.sum_univ_two,Fin.sum_univ_one,Fin.sum_univ_two]
  linarith only [bound]

private theorem twoMovingWeight {P : Pencil k 6} {W A : Submodule k (Vec k 6)} {w : Vec ℝ 8}
    (C : WeightedCoordinates P W (coordinateAnnihilator A) 2 1 3 w) (p : Vec k 2)
    (rad : restrictedMatrixRadical (P.matrix p) (coordinateAnnihilator A)=W)
    (image : ∀ t : Vec k 2,t≠0 → W.map (P.matrix t).mulVecLin=A) (common : P.commonRadical=⊥) :
    (∑ i,w i)-Finset.univ.sup' Finset.univ_nonempty w≤5/2 := by
  obtain ⟨rows,cols,all⟩ := P.crossCoordinateRows W A image common C.t C.normalIndependent C.z C.crossIndependent
    C.crossDisjoint (by rw [sup_comm]; exact C.crossSpan) C.b
  let H (i j : Fin 2) (l : Fin 3) := C.z j ⬝ᵥ (P.matrix (C.t i)) *ᵥ (C.b l : Vec k 6)
  have reg := weightedResidual C p rad
  have bound := twoCrossBlock_weight H rows cols all C.u C.h C.a (C.d 0) _
    C.crossWeight C.radicalBound C.normalNonneg (by
      simpa only [Nat.cast_one,one_mul,Fin.sum_univ_one,add_comm] using reg)
  rw [C.totalWeight,Fin.sum_univ_two,Fin.sum_univ_two,Fin.sum_univ_one]
  linarith only [bound]

/-- Both genuinely moving rank-five pencils satisfy the rectangular
weight alternative, without a normal form over the number field. -/
theorem fiveMovingBlock_weight [CharZero k] (P : Pencil k 6) {G : Poly k 8} (hom : G.IsHomogeneous 3) (model : P.hasModel G)
    (w : Vec ℝ 8) (weights : normalWeights G w) (block : P.movingBlock 5 0 1 3 ∨ P.movingBlock 5 0 2 1) :
    (∑ i,w i)-Finset.univ.sup' Finset.univ_nonempty w≤5/2 := by
  rcases block with ⟨_,_,p,A,_,_,common,e,s,inside,pr,image⟩ | ⟨_,_,p,A,_,_,common,e,s,inside,pr,image⟩
  · have dim := coordinateAnnihilator_rank A
    have inc := Submodule.finrank_mono inside
    have d : finrank k (coordinateAnnihilator A)=5 := by omega
    have f : finrank k P.maximalRadicalSpan=2 := by omega
    obtain ⟨C⟩ := P.weightedCoordinates_exists (e:=1) (s:=3) (f:=2) hom model w weights _ _ inside (by decide) d f
    exact oneMovingWeight C p pr (fun t h ↦ (image t h).1) (Submodule.finrank_eq_zero.mp common)
  · have dim := coordinateAnnihilator_rank A
    have inc := Submodule.finrank_mono inside
    have d : finrank k (coordinateAnnihilator A)=4 := by omega
    have f : finrank k P.maximalRadicalSpan=3 := by omega
    obtain ⟨C⟩ := P.weightedCoordinates_exists (e:=2) (s:=1) (f:=3) hom model w weights _ _ inside (by decide) d f
    exact twoMovingWeight C p pr (fun t h ↦ (image t h).1) (Submodule.finrank_eq_zero.mp common)

end DimensionGrowth.Pencil
