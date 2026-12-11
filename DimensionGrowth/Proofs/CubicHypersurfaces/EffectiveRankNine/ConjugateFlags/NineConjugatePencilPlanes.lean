/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineRankSixResidualPencil
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.SharedRootTensorZeroPair
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Radicals.QuadricSharedRootGroundPair

/-! The zero-cubic common-root case at rank six. The two conjugate
six-dimensional planes span a ground seven-space in the cubic and meet
in a ground five-space. The section singular points over the residue
field consist of exactly this five-space. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

theorem nineConjugateSharedRootFlag_planes {k : Type} [Field k] [IsGalois k (Alg k)] [NeZero (2:Alg k)]
    {F : Poly k 9} (hom : F.IsHomogeneous 3) {H : Submodule k (Vec k 9)} {A S : Submodule (Alg k) (Vec (Alg k) 9)}
    (flag : normalFlag (geometric F) A S (baseSpace H) 6) (width : finrank (Alg k) S+3=9)
    (res : nineConjugateSharedRootFlag F H S) :
    ∃ (S' : Submodule (Alg k) (Vec (Alg k) 9)) (V D : Submodule k (Vec k 9)),S≠S' ∧
      baseSpace V=S ⊔ S' ∧ baseSpace D=S ⊓ S' ∧ finrank k V=7 ∧ finrank k D=5 ∧
      (∀ x∈V,eval x F=0) ∧
      (∃ σ : Alg k ≃ₐ[k] Alg k,geometricPlaneAction 9 σ S=S' ∧ geometricPlaneAction 9 σ S'=S) ∧
      (D : Set (Vec k 9))={x | x∈H ∧ ∀ d∈H,eval x (polar F d)=0} := by
  obtain ⟨nonsplit,E,T,syst,zero⟩ := res
  obtain ⟨S',V,D,ne,vg,dg,total,vw,dw,van,swap,sing⟩ :=
    quadricSharedRoot_groundSectionPair hom flag width syst zero nonsplit
  exact ⟨S',V,D,ne,vg.trans total.symm,dg,by omega,by omega,van,swap,sing⟩

end DimensionGrowth
