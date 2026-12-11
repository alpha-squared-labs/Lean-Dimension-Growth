/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineSquareRemainingRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineSharedRootCubeRows
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.SharedRootOriginalFlag

/-! In full transverse rank the surviving geometric binary pencil
has a common root, its intermediate hyperplane is contained in the
cubic, and its six-dimensional component span does not descend. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

def nineConjugateSharedRootFlag {k : Type} [Field k] (F : Poly k 9) (H : Submodule k (Vec k 9))
    (S : Submodule (Alg k) (Vec (Alg k) 9)) : Prop :=
  (¬ ∃ U : Submodule k (Vec k 9),baseSpace U=S) ∧
  ∃ E T : Submodule (Alg k) (Vec (Alg k) 9),
    sharedRootTensorFlag (geometric F) E S T (baseSpace H) ∧ (∀ v∈T,eval v (geometric F)=0)

theorem nineRankSix_remaining_sharedRoot {k : Type} [Field k] [IsGalois k (Alg k)] [NeZero (2:k)]
    [NeZero (2:Alg k)] [NeZero (3:Alg k)] {F : Poly k 9} (hom : F.IsHomogeneous 3)
    {H : Submodule k (Vec k 9)} {A S : Submodule (Alg k) (Vec (Alg k) 9)}
    (flag : normalFlag (geometric F) A S (baseSpace H) 6) (width : finrank (Alg k) S+3=9)
    (active : ∃ d∈S,∃ x∈baseSpace H,eval x (polar (geometric F) d)≠0)
    (restrictions : nineBinaryRankRestrictions (geometric F) A S (baseSpace H) 6)
    (multi : ¬nineDescendedTwoOutputFlag F H S 6)
    (square : ¬nonzeroSquareOutput (geometric F) S (baseSpace H)) : nineConjugateSharedRootFlag F H S := by
  have gh : (geometric F).IsHomogeneous 3 := hom.map _
  have hd := flag.2.2.1
  have rel : finrank (Alg k) S+2=finrank (Alg k) (baseSpace H) := by omega
  obtain van|one|sq|full|coprime|shared := normalFlag_binaryOutputClassification_of_odd gh flag rel
  · obtain ⟨d,ds,x,xh,nz⟩ := active
    exact (nz ((van ds).2 x xh)).elim
  · have impossible := (restrictions.2 ⟨_,one⟩).1
    omega
  · exact (square sq).elim
  · exact (multi (nineDescendedTwoOutputFlag_of_geometricOutputs hom flag width ⟨_,Or.inl full⟩)).elim
  · exact (multi (nineDescendedTwoOutputFlag_of_geometricOutputs hom flag width ⟨_,Or.inr coprime⟩)).elim
  obtain ⟨inside,size⟩ := sharedRootBinaryOutput_vertex_of_odd gh flag rel shared
  obtain ⟨L,V,onto,out,kerL,kerV,form⟩ := sharedRootBinaryOutput_coordinates_of_odd gh shared
  obtain tensor := sharedRootTensorFlag_of_coordinates_of_odd gh flag inside L V onto out kerL kerV form
  let w := (LinearMap.proj (R:=Alg k) (φ:=fun _ : Fin 2 ↦ Alg k) 1).comp L
  let T := baseSpace H ⊓ w.ker
  have tensor' : sharedRootTensorFlag (geometric F) (sectionVertexSpace (geometric F) (baseSpace H)) S T (baseSpace H) := tensor
  refine ⟨?_,_,T,tensor',?_⟩
  · rintro ⟨U,desc⟩
    apply multi
    let I := U ⊓ sectionVertexSpace F H
    have sub : I≤H := fun _ hx ↦ hx.2.1
    have geo : baseSpace I ≤ sectionVertexSpace (geometric F) (baseSpace H) := by
      have inc : baseSpace I≤baseSpace H := Submodule.span_mono (Set.image_mono sub)
      intro d ds
      refine ⟨inc ds,?_⟩
      intro x xh
      by_contra bad
      obtain ⟨a,ha,v,hv,nz⟩ := normalFlag_positive_ground hom sub ⟨d,ds,x,xh,bad⟩
      exact nz (ha.2.2 v hv)
    have dim := (baseSpace_finrank I).symm.le.trans (Submodule.finrank_mono geo)
    exact ⟨rfl,U,desc,dim.trans (by omega)⟩
  · intro x xh
    by_contra nz
    exact multi (nineDescendedTwoOutputFlag_of_sharedRootCube hom flag width tensor' ⟨x,xh,nz⟩)

end DimensionGrowth
