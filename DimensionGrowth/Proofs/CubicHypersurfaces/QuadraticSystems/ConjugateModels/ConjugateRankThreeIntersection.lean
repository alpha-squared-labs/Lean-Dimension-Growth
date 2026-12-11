/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.ConjugateRankThreeClasses
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.ConjugateRankFourCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.ConjugateLowPolarBoundary
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalVertex
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange

/-! The two ranks of the descended intersection and sum in the conjugate
rank-three case of the quadric-span count in effective rank eight. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- Over the ground field the sum has codimension five. Exactly one polar
direction survives on the intersection, irrespective of the original vertex. -/
theorem conjugateRankThree_radicalDimensions {K : Type} [Field K] [NumberField K] {n : ℕ} {F : Poly K n}
    (cubic : geoForm 3 F) (rank : effective F=8) (cod : singularCodim F 3)
    (H I D : Submodule K (Vec K n)) {A A' S S' : Submodule (Alg K) (Vec (Alg K) n)}
    (flag : normalFlag (geometric F) A S (baseSpace H) 3) (flag' : normalFlag (geometric F) A' S' (baseSpace H) 3)
    (width : finrank (Alg K) S+3=n) (same : finrank (Alg K) A=finrank (Alg K) A')
    (distinct : A≠A') (spanDistinct : S≠S') (cross : A ≤ S ⊓ S') (cross' : A' ≤ S ⊓ S')
    (inter : baseSpace I=A ⊓ A') (sum : baseSpace D=A ⊔ A') :
    finrank K D+5=n ∧ finrank K I+7=n ∧ directionalRank F I=1 := by
  obtain ⟨_,dimD⟩ := conjugateRadical_intersectionFlag cubic H flag flag' width same distinct spanDistinct cross cross' sum
  have dimA : finrank (Alg K) A+3=finrank (Alg K) S := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,h⟩ := flag
    exact h
  have dimA' : finrank (Alg K) A'+3=finrank (Alg K) S' := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,h⟩ := flag'
    exact h
  have dimBoth := Submodule.finrank_sup_add_finrank_inf_eq A A'
  rw [← sum,← inter,baseSpace_finrank,baseSpace_finrank] at dimBoth
  have dimI : finrank K I+7=n := by omega
  obtain ⟨d,hd,ambient⟩ := cod
  have inA := normalFlag_fullVertexInRadical (cubic.1.map _) flag (d:=d) (by omega) hd
  have inA' := normalFlag_fullVertexInRadical (cubic.1.map _) flag' (d:=d) (by omega) hd
  have inI := kernelSpace_le_of_geometric F I (inter ▸ le_inf inA inA')
  have active := smallRadical_polarRank F I inI
  have kernel : effective F + finrank K (kernelSpace F)=n := by
    rw [kernelSpace,(vertex_kernel_rank F).1,Submodule.span_eq]
    exact (vertex_kernel_rank F).2
  exact ⟨by omega,dimI,by omega⟩

end DimensionGrowth
