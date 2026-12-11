/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.ConjugateFlags.NineDescendedZeroCentreRows
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Radicals.QuadricRadicalGeometricFactor
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagBlockFrame
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricResidueFlagDescent
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricHighRankOriginal
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourierRows
import all DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricGroundFlagRows
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricSplitIntrinsicRows
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryVertexQuotient

/-! In transverse rank three, the original radical polars without a
geometric common hyperplane cut the free zero-centre displacement to
dimension at most four. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem nineRankThree_unfactored_zeroCentreOriginal_rows (gauss : Claim.quadraticAndScalarSums) :
    ∃ (C : ℝ) (b : ℕ),0≤C ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] [NeZero (2:Alg k)],
      3<Fintype.card k → ∀ (F : Poly k 9),F.IsHomogeneous 3 → effective F=9 →
      ∀ (H U : Submodule k (Vec k 9)) (A : Submodule (Alg k) (Vec (Alg k) 9)),
      normalFlag (geometric F) A (baseSpace U) (baseSpace H) 3 → finrank k U=6 →
      noCommonRadicalHyperplane (geometric F) A (baseSpace U) →
      (∃ d∈baseSpace U,∃ x∈baseSpace H,eval x (polar (geometric F) d)≠0) →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (n:=9) (fun z ↦ if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
        scalarPiece ψ F {x | x∉H} (fun h x s r ↦ s*r*(s+r)≠0 ∧ x+(r/(s+r)) • h∈H) (front z) (back z)) C b := by
  obtain ⟨K,b,nn,rows⟩ := NineRegular.zeroCentre_original_rows_of_shiftSupport gauss
  obtain ⟨j,lift⟩ := nineDescended_zeroCentrePullback b
  refine ⟨K,j,nn,?_⟩
  intro k _ _ _ _ _ size F hom eff H U A flag width unfactored active ψ nt
  obtain ⟨D,ground⟩ := normalFlag_ground_of_span hom flag
  obtain ⟨E,M,B,c,sym,rk,bh,_,span,hyper,model,output,kill⟩ := normalFlag_quadricBlockFrame_radical hom ground width
  have factors := quadricRadical_geometricUnfactored hom flag width unfactored E M rk B bh span output kill
  let L := E.trans (splitEndpointCoordinates k 6 3).symm
  let G := linearPullback L.symm.toLinearMap F
  have eq : F=linearPullback L.toLinearMap G := frame_inverse_pullback L F
  have cub := homogeneous_linearPullback L.symm.toLinearMap hom
  have geff : effective G=9 := le_antisymm (effective_le_variables G)
    (eff.symm.le.trans (eq ▸ effective_pullback_le_effective L.toLinearMap G))
  have std (x : Vec k 6) (t : Vec k 3) : eval (Fin.append x t) G=quadricZeroCentreModel M B (fun z ↦ eval z c) x t := by
    have pre : L.symm (Fin.append x t)=E.symm (x,t) := by
      change E.symm ((splitEndpointCoordinates k 6 3) ((splitEndpointCoordinates k 6 3).symm (x,t)))=_
      rw [LinearEquiv.apply_symm_apply]
    rw [show G=_ from rfl,eval_linearPullback,show L.symm.toLinearMap (Fin.append x t)=E.symm (x,t) from pre,model]
  have hit (v : Vec k 9) : v∈H ↔ back (m:=6) (n:=3) (L v) 0=0 := by
    change v∈H ↔ Fin.append (E v).1 (E v).2 ((0:Fin 3).natAdd 6)=0
    rw [Fin.append_right,hyper]
  have ess := quadricZeroCentre_tangentEssential_of_effective size G cub geff M sym B _ std
  obtain ⟨P,cx,dim,contains⟩ := NineRegular.zeroShift_displacements_of_unfactored_rankThree M sym rk B bh ess factors
  have support : NineRegular.zeroShiftSupport M B 4 (fun _ ↦ True) :=
    ⟨P,cx,dim,fun d p hp _ ↦ contains d p hp⟩
  have pos := blockOutput_positive hom ground (normalFlag_positive_ground hom ground.2.1 active) E B span hyper output
  exact lift k F H L hit ψ nt K nn (rows k size G cub geff M sym B bh support pos _ std ψ nt)

end DimensionGrowth
