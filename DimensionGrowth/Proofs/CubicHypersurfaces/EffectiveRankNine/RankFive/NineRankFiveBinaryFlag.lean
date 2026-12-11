/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFive.NineRankFiveBinaryDirection
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.ConjugateFlags.NineDescendedRegularAssembly
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreEssential
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricSplitIntrinsicRows
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricResidueFlagDescent
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricHighRankOriginal
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourierRows
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryVertexQuotient

/-! The original nonopposite row for every positive descended rank-five
flag whose radical polar has a null direction off the original
distinguished hyperplane. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem nineRankFive_binaryFlag_rows (gauss : Claim.quadraticAndScalarSums) (projection : Claim.projectScalarStrata) :
    ∃ (C : ℝ) (b p₀ : ℕ),0≤C ∧ ∀ (k : Type) [Field k] [Fintype k]
      [NeZero (2:k)] [NeZero (3:k)] [NeZero (2:Alg k)],p₀<ringChar k →
      ∀ (F : Poly k 9),F.IsHomogeneous 3 → effective F=9 →
      ∀ (H U : Submodule k (Vec k 9)) (A : Submodule (Alg k) (Vec (Alg k) 9)),
      normalFlag (geometric F) A (baseSpace U) (baseSpace H) 5 → finrank k U=6 →
      (∃ d∈baseSpace U,∃ x∈baseSpace H,eval x (polar (geometric F) d)≠0) → offHyperplaneRadicalDirection (geometric F) A (baseSpace H) →
      let O := {x : Vec (Alg k) 9 | x∉baseSpace H}
      admissibleOpen (baseSpace H) O b ∧ ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (n:=9) (fun z ↦
        if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
          scalarPiece ψ F {x | geomGrid O x} (fun _ _ s r ↦ s*r*(s+r)≠0) (front z) (back z)) C b := by
  classical
  obtain ⟨C,b,p,cp,regular⟩ := nineRankFive_binaryRegular_rows projection
  obtain ⟨K,j,nn,assemble⟩ := nineRankFive_descendedRegularToOriginal gauss C b cp
  refine ⟨K,j,max p 3,nn,?_⟩
  intro k _ _ _ _ _ char F hom eff H U A flag width active axis O
  have high : 3<ringChar k := (le_max_right ..).trans_lt char
  have size := high.trans_le (Nat.le_of_dvd Fintype.card_pos ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
  obtain ⟨D,ground⟩ := normalFlag_ground_of_span hom flag
  obtain ⟨E,M,B,c,sym,rk,bh,ch,span,hyper,form,output,kill⟩ := normalFlag_quadricBlockFrame_radical hom ground width
  obtain ⟨a,na,W,P,pHom,wy,binary⟩ := rankFive_binaryRadical_ground hom flag width axis E M rk B span hyper output kill
  let T := E.trans ((LinearEquiv.refl k (Vec k 6)).prodCongr W.symm)
  let Q (i : Fin 6) := linearPullback W.toLinearMap (B i)
  let c₀ := linearPullback W.toLinearMap c
  have values (t : Vec k 3) : quadricZeroCentreOutputs Q t=quadricZeroCentreOutputs B (W t) :=
    funext fun i ↦ eval_linearPullback W.toLinearMap t (B i)
  have qh (i) := homogeneous_linearPullback W.toLinearMap (bh i)
  have frame (x : Vec k 6) (t : Vec k 3) : T.symm (x,t)=E.symm (x,W t) := rfl
  have radical (t : Vec k 3) : eval t (quadricRadicalOutputMap M Q a)=eval (Fin.tail t) P := by rw [quadricRadicalOutput_eval,values,binary]
  have hyp (v) : v∈H ↔ (T v).2 0=0 := by
    change v∈H ↔ W.symm (E v).2 0=0
    rw [←wy (W.symm (E v).2),W.apply_symm_apply,hyper]
  let L := T.trans (splitEndpointCoordinates k 6 3).symm
  let G := linearPullback L.symm.toLinearMap F
  have eq : F=linearPullback L.toLinearMap G := frame_inverse_pullback L F
  have cub := homogeneous_linearPullback L.symm.toLinearMap hom
  have geff : effective G=9 := le_antisymm (effective_le_variables G) (eff.symm.le.trans (eq ▸ effective_pullback_le_effective L.toLinearMap G))
  have model (x : Vec k 6) (t : Vec k 3) : eval (Fin.append x t) G=quadricZeroCentreModel M Q (fun z ↦ eval z c₀) x t := by
    have pre : L.symm (Fin.append x t)=T.symm (x,t) := by
      change T.symm ((splitEndpointCoordinates k 6 3) ((splitEndpointCoordinates k 6 3).symm (x,t)))=_
      rw [LinearEquiv.apply_symm_apply]
    rw [show G=_ from rfl,eval_linearPullback,show L.symm.toLinearMap (Fin.append x t)=T.symm (x,t) from pre,frame,form,
      quadricZeroCentreModel,quadricZeroCentreModel,wy,values,eval_linearPullback]
    rfl
  have ess := quadricZeroCentre_tangentEssential_of_effective size G cub geff M sym Q _ model
  have nz : P≠0 := by
    intro zero
    apply na
    apply Subtype.ext
    apply ess a.val a.property
    intro t
    change a.val ⬝ᵥ quadricZeroCentreOutputs Q t=0
    rw [←quadricRadicalOutput_eval,radical,zero,map_zero]
  have hit (v) : v∈H ↔ back (m:=6) (n:=3) (L v) 0=0 := by
    change v∈H ↔ Fin.append (T v).1 (T v).2 ((0:Fin 3).natAdd 6)=0
    rw [Fin.append_right,hyp]
  apply assemble k size F hom eff H U A flag width active L hit
  exact regular k ((le_max_left ..).trans_lt char) G cub M sym rk Q qh a na P pHom nz radical c₀ (homogeneous_linearPullback _ ch) model

end DimensionGrowth
