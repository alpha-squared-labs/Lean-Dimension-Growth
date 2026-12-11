/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeBaseFreeFrame
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeBaseFreeRegular
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicOriginal
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricResidueFlagDescent
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagBlockFrame

/-! For an original rank-three marked flag with empty projective base in
the normal quotient, all its regular-centre pairs occupy one unrestricted row. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem nineRankThree_baseFree_originalRows : ∃ b,∀ (k : Type) [Field k] [Fintype k]
    [NeZero (2:k)] [NeZero (3:k)] [NeZero (2:Alg k)],ringChar k≠2 →
    ∀ (F : Poly k 9),F.IsHomogeneous 3 → ∀ (H U : Submodule k (Vec k 9)) (A : Submodule (Alg k) (Vec (Alg k) 9)),
    normalFlag (geometric F) A (baseSpace U) (baseSpace H) 3 → finrank k U=6 →
    baseFreeRadicalPolars (geometric F) A (baseSpace U) →
    let O := {x : Vec (Alg k) 9 | x∉baseSpace H}
    ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (n:=9) (fun z ↦
      if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
      scalarPiece ψ F {x | geomGrid O x} (fun h x s r ↦ s*r*(s+r)≠0 ∧ x+(r/(s+r)) • h∉H) (front z) (back z)) 8 b := by
  obtain ⟨b,lift⟩ := nineRegular_hyperplanePullback 56
  refine ⟨b,?_⟩
  intro k _ _ _ _ _ odd F hom H U A flag width free O ψ nt
  obtain ⟨D,ground⟩ := normalFlag_ground_of_span hom flag
  obtain ⟨E,M,B,c,sym,rank,bh,_,span,hyper,form,output,kill⟩ := normalFlag_quadricBlockFrame_radical hom ground width
  have base := quadricRadical_baseFreeFrame hom flag width free E M rank B bh span output kill
  let L := E.trans (splitEndpointCoordinates k 6 3).symm
  let G := linearPullback L.symm.toLinearMap F
  have model (x : Vec k 6) (t : Vec k 3) : eval (Fin.append x t) G=quadricZeroCentreModel M B (fun z ↦ eval z c) x t := by
    have pre : L.symm (Fin.append x t)=E.symm (x,t) := by
      change E.symm ((splitEndpointCoordinates k 6 3) ((splitEndpointCoordinates k 6 3).symm (x,t)))=_
      rw [LinearEquiv.apply_symm_apply]
    rw [show G=_ from rfl,eval_linearPullback,show L.symm.toLinearMap (Fin.append x t)=E.symm (x,t) from pre,form]
  have hit (v) : v∈H ↔ back (m:=6) (n:=3) (L v) 0=0 := by
    change v∈H ↔ Fin.append (E v).1 (E v).2 ((0:Fin 3).natAdd 6)=0
    rw [Fin.append_right,hyper]
  exact lift k F H L hit ψ nt 8 (by norm_num) (nineRankThree_baseFree_regularRows odd G M sym rank B bh base _ model _ ψ nt)

end DimensionGrowth
