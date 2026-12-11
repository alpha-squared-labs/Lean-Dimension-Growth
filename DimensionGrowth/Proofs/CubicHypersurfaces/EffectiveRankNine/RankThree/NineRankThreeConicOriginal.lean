/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicGround
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourierRows
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricHighRankOriginal
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricSplitIntrinsicRows
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricResidueFlagDescent
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagBlockFrame
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryVertexQuotient

/-! Transfer regular barycentres from the six-tangent block to the
original displacement-frequency grid. The transverse conic-image flag
requires only the original distinguished endpoint deletion. -/
public noncomputable section
open Matrix MvPolynomial Module
open scoped Classical
namespace DimensionGrowth

theorem nineRegular_hyperplanePullback (b : ℕ) : ∃ m,∀ (k : Type) [Field k] [Fintype k]
    (F : Poly k 9) (H : Submodule k (Vec k 9)) (L : Vec k 9 ≃ₗ[k] Vec k 9),
    (∀ v,v∈H ↔ back (m:=6) (n:=3) (L v) 0=0) →
    let G := linearPullback L.symm.toLinearMap F
    ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ C : ℝ,0≤C →
    fitsFifth (fun z : Vec k (9+9) ↦ quadricRegularCentreScalarPiece G {t : Vec k 3 | t 0≠0} ψ
      (front (n:=3) (front (n:=9) z)) (front (n:=3) (back (m:=9) z)) (back (m:=6) (front (n:=9) z)) (back (m:=6) (back (m:=9) z))) C b →
    let O := {x : Vec (Alg k) 9 | x∉baseSpace H}
    fitsFifth (n:=9) (fun z ↦ if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
      scalarPiece ψ F {x | geomGrid O x} (fun h x s r ↦ s*r*(s+r)≠0 ∧ x+(r/(s+r)) • h∉H) (front z) (back z)) C m := by
  obtain ⟨m,lift⟩ := fitsFifth_scalarPiece_surjectivePullback 9 9 b
  refine ⟨m,?_⟩
  intro k _ _ F H L hit G ψ nt C cp table O
  let Q := {x : Vec k 9 | back (m:=6) (n:=3) x 0≠0}
  let keep := fun h x : Vec k 9 ↦ fun s r : k ↦ s*r*(s+r)≠0 ∧ quadricCentreCoefficient (back (m:=6) x) (back (m:=6) h) s r≠0
  have eq : F=linearPullback L.toLinearMap G := frame_inverse_pullback L F
  have physical (h w : Vec k 9) : quadricRegularCentreScalarPiece G {t : Vec k 3 | t 0≠0} ψ
      (front (n:=3) h) (front (n:=3) w) (back (m:=6) h) (back (m:=6) w)=scalarPiece ψ G Q keep h w := by
    unfold quadricRegularCentreScalarPiece
    rw [show Fin.append (front (m:=6) (n:=3) h) (back (m:=6) (n:=3) h)=h from Fin.append_castAdd_natAdd,
      show Fin.append (front (m:=6) (n:=3) w) (back (m:=6) (n:=3) w)=w from Fin.append_castAdd_natAdd]
    rfl
  simp_rw [physical] at table
  have raised := lift k L.toLinearMap L.surjective ψ nt G Q ∅ keep C cp (by simpa only [Set.mem_empty_iff_false,ite_false] using table)
  let plus (h x : Vec k 9) (s r : k) := s*r*(s+r)≠0 ∧ x+(r/(s+r)) • h∉H
  have keepEq : plus=(fun h x ↦ keep (L.toLinearMap h) (L.toLinearMap x)) := by
    funext h x s r
    apply propext (and_congr_right fun good ↦ ?_)
    rw [hit,map_add,map_smul]
    exact (not_congr (quadricCentre_coefficient_zero_iff (back (m:=6) (L x)) (back (m:=6) (L h)) s r (right_ne_zero_of_mul good))).symm
  let gone (z : Vec k (9+9)) := geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z)
  have mask : {x : Vec k 9 | x∉H}=L.toLinearMap ⁻¹' Q := Set.ext fun v ↦ not_congr (hit v)
  have second : fitsFifth (n:=9) (fun z ↦ if gone z then 0 else scalarPiece ψ F {x | x∉H} plus (front z) (back z)) C m := by
    rw [keepEq,mask]
    apply raised.of_norm_le
    intro z
    rw [←eq]
    by_cases off : gone z <;> simp [off]
  have grid : {x | geomGrid O x}={x : Vec k 9 | x∉H} := Set.ext fun x ↦
    not_congr (SetLike.ext_iff.mp (show planeFieldPoints k (baseSpace H)=H from planeFieldPoints_extension H) x)
  rw [grid]
  exact second

theorem nineRankThree_conicTransverse_originalRows (projection : Claim.projectScalarStrata) :
    ∃ (C : ℝ) (b p₀ : ℕ),0≤C ∧ ∀ (k : Type) [Field k] [Fintype k]
      [NeZero (2:k)] [NeZero (3:k)] [NeZero (2:Alg k)],p₀<ringChar k →
      ∀ (F : Poly k 9),F.IsHomogeneous 3 → effective F=9 →
      ∀ (H U : Submodule k (Vec k 9)) (A : Submodule (Alg k) (Vec (Alg k) 9)),
      normalFlag (geometric F) A (baseSpace U) (baseSpace H) 3 → finrank k U=6 →
      transverseRadicalPolarKernel (geometric F) A (baseSpace H) →
      let O := {x : Vec (Alg k) 9 | x∉baseSpace H}
      ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (n:=9) (fun z ↦
        if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
          scalarPiece ψ F {x | geomGrid O x} (fun h x s r ↦ s*r*(s+r)≠0 ∧ x+(r/(s+r)) • h∉H) (front z) (back z)) C b := by
  classical
  obtain ⟨C,b,p,cp,regular⟩ := nineRankThree_conicTransverse_regularRows projection
  obtain ⟨j,lift⟩ := nineRegular_hyperplanePullback b
  refine ⟨C,j,max p 3,cp,?_⟩
  intro k _ _ _ _ _ char F hom eff H U A flag width axis O ψ nt
  have high : 3<ringChar k := (le_max_right ..).trans_lt char
  have size := high.trans_le (Nat.le_of_dvd Fintype.card_pos ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
  obtain ⟨D,ground⟩ := normalFlag_ground_of_span hom flag
  obtain ⟨E,M,B,c,sym,rk,bh,ch,span,hyper,form,output,kill⟩ := normalFlag_quadricBlockFrame_radical hom ground width
  obtain ⟨W,wy,binary⟩ := nineRankThree_conicGroundAxis hom flag axis E M B span hyper output kill
  let T := E.trans ((LinearEquiv.refl k (Vec k 6)).prodCongr W.symm)
  let Q (i : Fin 6) := linearPullback W.toLinearMap (B i)
  let c₀ := linearPullback W.toLinearMap c
  have values (t : Vec k 3) : quadricZeroCentreOutputs Q t=quadricZeroCentreOutputs B (W t) :=
    funext fun i ↦ eval_linearPullback W.toLinearMap t (B i)
  have qh (i) := homogeneous_linearPullback W.toLinearMap (bh i)
  have frame (x : Vec k 6) (t : Vec k 3) : T.symm (x,t)=E.symm (x,W t) := rfl
  have radical (a : M.mulVecLin.ker) (t : Vec k 3) : eval t (quadricRadicalOutputMap M Q a)=eval (flagTailLift (Fin.tail t)) (quadricRadicalOutputMap M Q a) := by
    rw [quadricRadicalOutput_eval M Q a t,quadricRadicalOutput_eval M Q a (flagTailLift (Fin.tail t)),values,values,binary]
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
  have hit (v) : v∈H ↔ back (m:=6) (n:=3) (L v) 0=0 := by
    change v∈H ↔ Fin.append (T v).1 (T v).2 ((0:Fin 3).natAdd 6)=0
    rw [Fin.append_right,hyp]
  exact lift k F H L hit ψ nt C cp (regular k ((le_max_left ..).trans_lt char) G cub geff M sym rk Q qh radical c₀ (homogeneous_linearPullback _ ch) model ψ nt)

end DimensionGrowth
