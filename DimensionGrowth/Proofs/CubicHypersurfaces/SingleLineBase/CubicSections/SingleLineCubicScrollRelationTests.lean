/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollImageDimensionTests
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollPrincipalRelation
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricSpecialization

/-! The principal cubic equation of the four outputs persists whenever
finitely many tests on the original output coefficients agree. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth.SingleLineCubicScroll
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem dimThree_iff {k : Type} [Field k] [IsAlgClosed k] (S : Set (Vec k 4))
    (nonempty : S.Nonempty) :
    affineDim S = 3 ↔ ¬dimAtMost S 2 ∧ dimAtMost S 3 := by
  constructor
  · intro dim
    refine ⟨fun low ↦ ?_,Or.inr ⟨3,dim,le_rfl⟩⟩
    have small := affineDim_le_of_dimAtMost (d := 2) low
    rw [dim] at small
    norm_num at small
  · rintro ⟨low,empty | ⟨i,dim,high⟩⟩
    · exact (nonempty.ne_empty empty).elim
    · have eq : i = 3 := by
        have : ¬(i : ℤ) ≤ 2 := fun le ↦ low (Or.inr ⟨i,dim,le⟩)
        omega
      simpa [eq] using dim

/-- Across algebraically closed fields in arbitrary characteristics, finite
coefficient tests preserve the irreducible cubic generator of the full
relation ideal. -/
theorem relationOutputTests : NormalOutputTests 4 4 (fun k _ M ↦
    ∃ P : Poly k 4, P.IsHomogeneous 3 ∧ Irreducible P ∧
      RingHom.ker (aeval (R:=k) M.outputs).toRingHom = Ideal.span {P}) := by
  classical
  intro R _ Q
  obtain ⟨A,testA⟩ := outputImageDimensionTests Q 2
  obtain ⟨B,testB⟩ := outputImageDimensionTests Q 3
  obtain ⟨C,testC⟩ := boundedOutputRelationTests Q 2
  obtain ⟨D,testD⟩ := boundedOutputRelationTests Q 3
  refine ⟨(A ∪ B) ∪ (C ∪ D),?_⟩
  intro k l _ _ _ _ φ ψ same M N old new source
  obtain ⟨dim,noQuad,cubic⟩ := (cubicRelation_characterization M.outputs M.quadratic).mp source
  apply (cubicRelation_characterization N.outputs N.quadratic).mpr
  have matchA := testA k l φ ψ (fun c hc ↦ same c (by simp [hc]))
  have matchB := testB k l φ ψ (fun c hc ↦ same c (by simp [hc]))
  have matchC := testC k l φ ψ (fun c hc ↦ same c (by simp [hc]))
  have matchD := testD k l φ ψ (fun c hc ↦ same c (by simp [hc]))
  have oldVal (x : Vec k 4) (i) : eval₂ φ x (Q i) = eval x (M.outputs i) := by
    rw [← old,eval_map]
  have newVal (x : Vec l 4) (i) : eval₂ ψ x (Q i) = eval x (N.outputs i) := by
    rw [← new,eval_map]
  simp only [oldVal,newVal] at matchA matchB
  simp only [old,new] at matchC matchD
  have lowHigh := (dimThree_iff _ (Set.range_nonempty _)).mp dim
  exact ⟨(dimThree_iff _ (Set.range_nonempty _)).mpr
    ⟨fun small ↦ lowHigh.1 (matchA.mpr small),matchB.mp lowHigh.2⟩,
    fun small ↦ noQuad (matchC.mpr small),matchD.mp cubic⟩

end DimensionGrowth.SingleLineCubicScroll
