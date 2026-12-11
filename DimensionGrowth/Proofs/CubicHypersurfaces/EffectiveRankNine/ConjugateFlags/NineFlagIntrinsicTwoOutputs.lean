/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.ConjugateFlags.NineFlagTwoOutputRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.FullBinaryOutputSection
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SingleOutput.CoprimeBinaryOutputSection
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputFlagDescent
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricResidueFlagDescent

/-! The coprime binary pencil and the full binary system give an intrinsic
six-dimensional singular section span in the prescribed hyperplane.
Galois conjugation preserves this span over the original residue field. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

theorem nineDescendedTwoOutputFlag_of_intrinsic {k : Type} [Field k] [IsGalois k (Alg k)] [NeZero (2:k)]
    {F : Poly k 9} (hom : F.IsHomogeneous 3) {A S : Submodule (Alg k) (Vec (Alg k) 9)}
    {H : Submodule k (Vec k 9)} (flag : normalFlag (geometric F) A S (baseSpace H) 6)
    (intrinsic : (S : Set (Vec (Alg k) 9))={x | x∈baseSpace H ∧ ∀ w∈baseSpace H,eval x (polar (geometric F) w)=0})
    (small : finrank (Alg k) (sectionVertexSpace (geometric F) (baseSpace H))≤4) :
    nineDescendedTwoOutputFlag F H S 6 := by
  let U := planeFieldPoints k S
  have desc : baseSpace U=S := intrinsicNormalFlag_span_descends flag intrinsic
  let I := U ⊓ sectionVertexSpace F H
  have inside : I≤H := fun _ hx ↦ hx.2.1
  have geo : baseSpace I≤sectionVertexSpace (geometric F) (baseSpace H) := by
    have inc : baseSpace I≤baseSpace H := Submodule.span_mono (Set.image_mono inside)
    intro d hd
    refine ⟨inc hd,?_⟩
    intro x hx
    by_contra bad
    obtain ⟨w,hw,z,hz,nz⟩ := normalFlag_positive_ground hom inside ⟨d,hd,x,hx,bad⟩
    exact nz (hw.2.2 z hz)
  exact ⟨rfl,U,desc,(baseSpace_finrank I).symm.le.trans ((Submodule.finrank_mono geo).trans small)⟩

theorem nineDescendedTwoOutputFlag_of_geometricOutputs {k : Type} [Field k] [IsGalois k (Alg k)]
    [NeZero (2:k)] [NeZero (2:Alg k)] {F : Poly k 9} (hom : F.IsHomogeneous 3)
    {A S : Submodule (Alg k) (Vec (Alg k) 9)} {H : Submodule k (Vec k 9)}
    (flag : normalFlag (geometric F) A S (baseSpace H) 6) (width : finrank (Alg k) S+3=9)
    (binary : ∃ E,fullBinaryOutput (geometric F) E S (baseSpace H) ∨
      coprimeBinaryOutput (geometric F) E S (baseSpace H)) : nineDescendedTwoOutputFlag F H S 6 := by
  obtain ⟨E,full|coprime⟩ := binary
  · apply nineDescendedTwoOutputFlag_of_intrinsic hom flag (fullBinaryOutput_intrinsicSpan (hom.map _) flag full)
    obtain ⟨eq,dim⟩ := fullBinaryOutput_sectionVertex_of_odd (F:=geometric F) (hom.map _) flag full
    rw [eq]
    omega
  · apply nineDescendedTwoOutputFlag_of_intrinsic hom flag (coprimeBinaryOutput_intrinsicSpan_field (hom.map _) flag coprime)
    obtain ⟨eq,dim⟩ := coprimeBinaryOutput_sectionVertex_of_odd (F:=geometric F) (hom.map _) flag coprime
    rw [eq]
    omega

end DimensionGrowth
