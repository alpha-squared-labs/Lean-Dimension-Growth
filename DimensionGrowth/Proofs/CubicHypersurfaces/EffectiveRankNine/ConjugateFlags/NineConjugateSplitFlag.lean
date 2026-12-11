/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.SharedRootTensorVertex
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.ConjugateFlags.NineConjugateSplittingField
public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricResidueFlagDescent
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.GeometricPlaneHeights
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ContainedLinearSpaces

/-! Recovering the full transverse matrix and its two independent
binary outputs in quadratic-field coordinates of the original cubic. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

theorem nineConjugateSharedRootFlag_embeddedFlag {k : Type} [Field k] [Fintype k] [NeZero (2:Alg k)]
    {F : Poly k 9} (hom : F.IsHomogeneous 3) {H : Submodule k (Vec k 9)} {A S : Submodule (Alg k) (Vec (Alg k) 9)}
    (flag : normalFlag (geometric F) A S (baseSpace H) 6) (width : finrank (Alg k) S+3=9)
    (res : nineConjugateSharedRootFlag F H S) (E : Type) [Field E] [Algebra k E] [FiniteDimensional k E]
    [Algebra E (Alg k)] [IsScalarTower k E (Alg k)]
    (degree : Even (finrank k E)) :
    let P := map (algebraMap k E) F
    let U := planeFieldPoints E S
    let J := planeFieldExtension E H
    (∃ B,normalFlag P B U J 6) ∧ finrank E U=6 ∧
      finrank E (U ⊓ sectionVertexSpace P J : Submodule E (Vec E 9))≤4 := by
  intro P U J
  let _ : NeZero (2:E) := ⟨fun h ↦ NeZero.ne (2:Alg k) (by simpa only [map_ofNat,map_zero] using congrArg (algebraMap E (Alg k)) h)⟩
  obtain ⟨T,_,swapS,swapT,_⟩ := nineConjugateSharedRootFlag_quadraticDefinition hom flag res
  have span : planeFieldExtension (Alg k) U=S := (conjugatePlanePair_splitOfSwap S T swapS swapT degree).1
  have hyper : planeFieldExtension (Alg k) J=baseSpace H := planeFieldExtension_tower H
  have coeff : map (algebraMap E (Alg k)) P=geometric F := by
    rw [show P=map (algebraMap k E) F from rfl,MvPolynomial.map_map]
    exact congrArg (fun f : k →+* Alg k ↦ map f F) (IsScalarTower.algebraMap_eq k E (Alg k)).symm
  have groundFlag := normalFlag_overField_of_span (L:=Alg k) (F:=P) (S:=U) (H:=J) (hom.map _)
    (show normalFlag (map (algebraMap E (Alg k)) P) A (planeFieldExtension (Alg k) U) (planeFieldExtension (Alg k) J) 6 by
      rwa [coeff,span,hyper])
  have wu := planeFieldExtension_finrank (L:=Alg k) U
  rw [span] at wu
  refine ⟨groundFlag,by omega,?_⟩
  let W := U ⊓ sectionVertexSpace P J
  have sub : W≤J := fun _ h ↦ h.2.1
  have wk : planeFieldExtension (Alg k) W≤S := span ▸ Submodule.span_mono (Set.image_mono (show W≤U from inf_le_left))
  have vertex : planeFieldExtension (Alg k) W ≤ sectionVertexSpace (geometric F) (baseSpace H) := by
    have wh : planeFieldExtension (Alg k) W ≤ baseSpace H := hyper ▸ Submodule.span_mono (Set.image_mono sub)
    intro d hd
    refine ⟨wh hd,?_⟩
    intro x hx
    by_contra bad
    obtain ⟨w,hw,t,ht,nz⟩ := normalFlag_positive_overField (L:=Alg k) (F:=P) (hom.map _) sub
      (show ∃ d∈planeFieldExtension (Alg k) W,∃ x∈planeFieldExtension (Alg k) J,
        eval x (polar (map (algebraMap E (Alg k)) P) d)≠0 by rw [hyper,coeff];exact ⟨d,hd,x,hx,bad⟩)
    exact nz (hw.2.2 t ht)
  obtain ⟨_,D,T',tensor,_⟩ := res
  have ker := sharedRootTensor_kernelRank tensor
  have cut := sharedRootTensor_vertexOnSpan (hom.map _) tensor
  have bound := Submodule.finrank_mono ((le_inf wk vertex).trans cut)
  rw [planeFieldExtension_finrank] at bound
  change finrank E W≤4
  omega

theorem nineConjugateSharedRootFlag_splitFlag {k : Type} [Field k] [Fintype k] [NeZero (2:Alg k)]
    {F : Poly k 9} (hom : F.IsHomogeneous 3) {H : Submodule k (Vec k 9)} {A S : Submodule (Alg k) (Vec (Alg k) 9)}
    (flag : normalFlag (geometric F) A S (baseSpace H) 6) (width : finrank (Alg k) S+3=9)
    (res : nineConjugateSharedRootFlag F H S) (E : IntermediateField k (Alg k)) [FiniteDimensional k E]
    (degree : Even (finrank k E)) :
    let P := map (algebraMap k E) F
    let U := planeFieldPoints E S
    let J := planeFieldExtension E H
    (∃ B,normalFlag P B U J 6) ∧ finrank E U=6 ∧
      finrank E (U ⊓ sectionVertexSpace P J : Submodule E (Vec E 9))≤4 :=
  nineConjugateSharedRootFlag_embeddedFlag hom flag width res E degree

end DimensionGrowth
