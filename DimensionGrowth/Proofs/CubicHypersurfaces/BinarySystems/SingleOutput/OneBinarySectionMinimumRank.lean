/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineBinaryHessian
import all DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.Geometry.PlaneConicDoubleLinePolarWitness

/-! An ordinary node on the ternary section forces every section Hessian
off the section vertex to have restricted rank at least two. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

theorem oneBinaryOutput_singularSectionDirection {k : Type} [Field k] [NeZero (2:k)] {n : ℕ}
    {F : Poly k n} (hom : F.IsHomogeneous 3) {E S H : Submodule k (Vec k n)}
    (binary : oneBinaryOutput F E S H) (v : Vec k n) (vh : v∈H) (outside : v∉E) :
    finrank k (restrictedMatrixRadical (hessian F v) H)+2≤finrank k H := by
  obtain ⟨_,sh,_,L,f,Q,onto,active,sym,det,ker,flag,output⟩ := binary
  obtain ⟨s,fs⟩ : ∃ s : S,f s≠0 := by by_contra! zero;exact active (LinearMap.ext zero)
  have node := binaryTangent_restriction hom sh s L f Q onto sym det ker fs output
  by_contra small
  have low : finrank k H≤finrank k (restrictedMatrixRadical (hessian F v) H)+1 := by omega
  have ss : s.val∈restrictedMatrixRadical (hessian F s.val) H := by rw [node.1];exact s.property
  have iso : s.val ⬝ᵥ hessian F v *ᵥ s.val=0 := by
    rw [cubicHessian_triple_swap hom v s.val s.val]
    exact ((mem_restrictedMatrixRadical ..).mp ss).2 v vh
  have dead := isotropic_mem_radical_of_rank_one _ (hessian_isSymm F v) H low s.val (sh s.property) iso
  have inS : v∈S := by
    rw [←node.1]
    refine (mem_restrictedMatrixRadical ..).mpr ⟨vh,fun z zh ↦ ?_⟩
    change z ⬝ᵥ hessian F s.val *ᵥ v=0
    rw [cubicHessian_mul_swap hom s.val v]
    exact ((mem_restrictedMatrixRadical ..).mp dead).2 z zh
  let v' : S := ⟨v,inS⟩
  have fv : f v'≠0 := fun eq ↦ outside ((flag v').mp eq)
  have actual := binaryTangent_restriction hom sh v' L f Q onto sym det ker fv output
  change restrictedMatrixRadical (hessian F v) H=S ∧ _ at actual
  apply small
  rw [actual.1,actual.2]

end DimensionGrowth
