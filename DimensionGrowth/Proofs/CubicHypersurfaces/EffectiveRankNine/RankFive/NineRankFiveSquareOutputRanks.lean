/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFive.NineRankFiveSquareFlagRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NinePositiveHessianExclusions
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.BinaryOutputClassification
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricResidueFlagDescent

/-! A square radical polar in the remaining rank-five flag is
incompatible with a single nonsingular binary output. After the single
square output is removed, at least two binary equations remain over the
field of definition of the span. -/
public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem nineRankFive_squareGround_vertex {k : Type} [Field k] [NeZero (2:k)] [NeZero (2:Alg k)]
    {F : Poly k 9} (hom : F.IsHomogeneous 3) {H U : Submodule k (Vec k 9)} {A : Submodule (Alg k) (Vec (Alg k) 9)}
    (flag : normalFlag (geometric F) A (baseSpace U) (baseSpace H) 5) (six : finrank k U=6)
    (active : ∃ d∈baseSpace U,∃ x∈baseSpace H,eval x (polar (geometric F) d)≠0)
    (restr : nineBinaryRankRestrictions (geometric F) A (baseSpace U) (baseSpace H) 5)
    (pure : squareRadicalPolar (geometric F) A (baseSpace H))
    (noSquare : ¬nonzeroSquareOutput (geometric F) (baseSpace U) (baseSpace H)) :
    finrank k (U⊓sectionVertexSpace F H : Submodule k (Vec k 9))≤4 := by
  let G := geometric F
  let S := baseSpace U
  let H₀ := baseSpace H
  have ds : finrank (Alg k) S=6 := (baseSpace_finrank U).trans six
  have dh : finrank (Alg k) H₀+1=9 := flag.2.2.1
  have width : finrank (Alg k) S+2=finrank (Alg k) H₀ := by omega
  obtain ⟨P⟩ := normalFlag_binaryOutputCoordinates_of_odd (hom.map _) flag width
  have multi : 2≤finrank (Alg k) P.output.range := by
    by_contra! small
    by_cases empty : finrank (Alg k) P.output.range=0
    · obtain ⟨d,ds,x,xh,live⟩ := active
      exact live (((P.zero_iff.mp empty) ds).2 x xh)
    rcases P.rankOne_of_odd (hom.map _) flag width (show finrank (Alg k) P.output.range=1 by omega) with nonsing|sq
    · obtain ⟨u,l,c,ua,nu,hl,_,square⟩ := pure
      obtain ⟨d,da,unlike⟩ := (restr.2 ⟨_,nonsing⟩).2 rfl l hl
      have one : finrank (Alg k) A=1 := by have h : finrank (Alg k) A+5=6 := restr.1;omega
      have nonzero : (⟨u,ua⟩ : A)≠0 := fun h ↦ nu (congrArg Subtype.val h)
      obtain ⟨s,sm⟩ := exists_smul_eq_of_finrank_eq_one one nonzero (⟨d,da⟩ : A)
      have eq : s • u=d := congrArg Subtype.val sm
      obtain ⟨x,bad⟩ := unlike (s*c)
      apply bad
      rw [←eq,eval_polar_eq_dot_gradient,show dot (s • u) (gradientAt G x)=s*dot u (gradientAt G x) from smul_dotProduct ..,
        ←eval_polar_eq_dot_gradient,square,mul_assoc]
    · exact noSquare sq
  have size := P.rank_add_vertex
  let I := U ⊓ sectionVertexSpace F H
  have inc : I≤H := fun _ hx ↦ hx.2.1
  have incl : baseSpace I≤S⊓sectionVertexSpace G H₀ := by
    intro d hd
    refine ⟨Submodule.span_mono (Set.image_mono (show I≤U from inf_le_left)) hd,
      Submodule.span_mono (Set.image_mono inc) hd,?_⟩
    intro x hx
    by_contra bad
    obtain ⟨w,hw,z,hz,nz⟩ := normalFlag_positive_ground hom inc ⟨d,hd,x,hx,bad⟩
    exact nz (hw.2.2 z hz)
  have bound := (baseSpace_finrank I).symm.le.trans (Submodule.finrank_mono incl)
  change finrank (Alg k) P.output.range+finrank (Alg k) ↥(S⊓sectionVertexSpace G H₀)=finrank (Alg k) S at size
  change finrank k I≤4
  omega

end DimensionGrowth
