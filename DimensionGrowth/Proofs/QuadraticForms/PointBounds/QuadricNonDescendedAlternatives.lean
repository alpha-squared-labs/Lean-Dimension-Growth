/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.BinaryOutputClassification
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.FullBinaryOutputSection
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SingleOutput.CoprimeBinaryOutputSection
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputFlagDescent
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.SharedRootCubicSection
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.SharedRootOriginalFlag

/-! A positive geometric flag whose span does not descend can only have a
single nonsingular output or a common-root pencil with vanishing residual cubic. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

theorem quadricNondescended_binaryAlternatives {k : Type} [Field k] [IsGalois k (Alg k)]
    [NeZero (2:Alg k)] [NeZero (3:Alg k)] {n R : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous 3) (cod : singularCodim F 3)
    {A S : Submodule (Alg k) (Vec (Alg k) n)} {H : Submodule k (Vec k n)}
    (flag : normalFlag (geometric F) A S (baseSpace H) R)
    (width : finrank (Alg k) S+3=n)
    (positive : ∃ d∈S,∃ x∈baseSpace H,eval x (polar (geometric F) d)≠0)
    (nonsplit : ¬∃ U : Submodule k (Vec k n),baseSpace U=S) :
    oneBinaryOutput (geometric F) (S ⊓ sectionVertexSpace (geometric F) (baseSpace H)) S (baseSpace H) ∨
      ∃ T, sharedRootTensorFlag (geometric F) (sectionVertexSpace (geometric F) (baseSpace H)) S T (baseSpace H) ∧
        ∀ x∈T,eval x (geometric F)=0 := by
  have gh : (geometric F).IsHomogeneous 3 := hom.map _
  have hd := flag.2.2.1
  have rel : finrank (Alg k) S+2=finrank (Alg k) (baseSpace H) := by omega
  have different (span : (S : Set _)={x | x∈baseSpace H ∧ ∀ w∈baseSpace H,eval x (polar (geometric F) w)=0}) :
      False := nonsplit ⟨_,intrinsicNormalFlag_span_descends flag span⟩
  obtain van|one|sq|full|coprime|shared := normalFlag_binaryOutputClassification_of_odd gh flag rel
  · obtain ⟨d,ds,x,xh,nz⟩ := positive
    exact (nz ((van ds).2 x xh)).elim
  · exact Or.inl one
  · obtain ⟨p,ph,f,fp,square,active⟩ := sq
    exact (different (squareOutput_reducedSingularSpan_of_odd hom cod flag rel f p ph fp square active)).elim
  · exact (different (fullBinaryOutput_intrinsicSpan gh flag full)).elim
  · exact (different (coprimeBinaryOutput_intrinsicSpan_field gh flag coprime)).elim
  obtain ⟨inside,_⟩ := sharedRootBinaryOutput_vertex_of_odd gh flag rel shared
  obtain ⟨L,V,onto,out,kerL,kerV,form⟩ := sharedRootBinaryOutput_coordinates_of_odd gh shared
  have tensor := sharedRootTensorFlag_of_coordinates_of_odd gh flag inside L V onto out kerL kerV form
  refine Or.inr ⟨_,tensor,?_⟩
  intro x hx
  by_contra nonzero
  exact different (sharedRootCube_intrinsicSpan_of_odd gh flag tensor ⟨x,hx,nonzero⟩)

end DimensionGrowth
