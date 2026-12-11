/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFive.NineRankFiveProductDescent
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularZeroCentre
import all DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricGroundFlagRows
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricSplitIntrinsicRows
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricMarkedEndpointAdmissible
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricResidueFlagDescent
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricHighRankOriginal
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourierRows
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryVertexQuotient

/-! The original nonopposite row for every positive descended rank-five
flag whose radical polar has two distinct linear factors, with the
distinguished hyperplane as one factor. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem nineRankFive_productFlag_rows (gauss : Claim.quadraticAndScalarSums) (projection : Claim.projectScalarStrata) :
    ∃ (C : ℝ) (b p₀ : ℕ),0≤C ∧ ∀ (k : Type) [Field k] [Fintype k]
      [NeZero (2:k)] [NeZero (3:k)] [NeZero (2:Alg k)],p₀<ringChar k →
      ∀ (F : Poly k 9),F.IsHomogeneous 3 → effective F=9 →
      ∀ (H U : Submodule k (Vec k 9)) (A : Submodule (Alg k) (Vec (Alg k) 9)),
      normalFlag (geometric F) A (baseSpace U) (baseSpace H) 5 → finrank k U=6 →
      (∃ d∈baseSpace U,∃ x∈baseSpace H,eval x (polar (geometric F) d)≠0) → productRadicalPolar (geometric F) A (baseSpace H) →
      let O := {x : Vec (Alg k) 9 | x∉baseSpace H}
      admissibleOpen (baseSpace H) O b ∧ ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (n:=9) (fun z ↦
        if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
          scalarPiece ψ F {x | geomGrid O x} (fun _ _ s r ↦ s*r*(s+r)≠0) (front z) (back z)) C b := by
  classical
  obtain ⟨K,d,nn,singular⟩ := NineRegular.zeroCentre_original_rows gauss
  obtain ⟨C,b,p,cp,regular⟩ := nineRankFive_productRegular_rows projection
  obtain ⟨j,lift⟩ := fitsFifth_scalarPiece_surjectivePullback 9 9 (d+b)
  refine ⟨K+C,max 13 j,max p 3,add_nonneg nn cp,?_⟩
  intro k _ _ _ _ _ char F hom eff H U A flag width active prod O
  have sz : finrank (Alg k) (baseSpace U)+3=9 := by rw [baseSpace_finrank,width]
  have adm := quadricMarkedEndpointOpen_admissible hom eff flag sz none
  have mark : quadricMarkedEndpointOpen (geometric F) A (baseSpace U) (baseSpace H) 5 none=O := by
    ext v
    exact ⟨And.left,fun off ↦ ⟨off,fun _ bad ↦ (by decide : (5:ℕ)≠4) bad |>.elim⟩⟩
  rw [mark] at adm
  obtain ⟨cx,V,m,len,vh,cut,stable⟩ := adm
  refine ⟨⟨cx.enlarge (le_max_left ..),V,m,len.trans (le_max_left ..),vh,cut,stable⟩,?_⟩
  intro ψ nt
  have high : 3<ringChar k := (le_max_right ..).trans_lt char
  have size := high.trans_le (Nat.le_of_dvd Fintype.card_pos ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
  obtain ⟨D,ground⟩ := normalFlag_ground_of_span hom flag
  obtain ⟨E,M,B,c,sym,rk,bh,ch,span,hyper,form,output,kill⟩ := normalFlag_quadricBlockFrame_radical hom ground width
  obtain ⟨a,na,W,wy,product⟩ := rankFive_productRadical_ground hom flag width prod E M rk B span hyper output kill
  let T := E.trans ((LinearEquiv.refl k (Vec k 6)).prodCongr W.symm)
  let Q (i : Fin 6) := linearPullback W.toLinearMap (B i)
  let c₀ := linearPullback W.toLinearMap c
  have values (t : Vec k 3) : quadricZeroCentreOutputs Q t=quadricZeroCentreOutputs B (W t) :=
    funext fun i ↦ eval_linearPullback W.toLinearMap t (B i)
  have qh (i) := homogeneous_linearPullback W.toLinearMap (bh i)
  have frame (x : Vec k 6) (t : Vec k 3) : T.symm (x,t)=E.symm (x,W t) := rfl
  have radical (t : Vec k 3) : eval t (quadricRadicalOutputMap M Q a)=t 0*t 1 := by rw [quadricRadicalOutput_eval,values,product]
  have hyp (v) : v∈H ↔ (T v).2 0=0 := by
    change v∈H ↔ W.symm (E v).2 0=0
    rw [←wy (W.symm (E v).2),W.apply_symm_apply,hyper]
  have pos := blockOutput_positive hom ground (normalFlag_positive_ground hom ground.2.1 active) T Q
    (fun v ↦ by change v∈U ↔ W.symm (E v).2=0;rw [span,LinearEquiv.map_eq_zero_iff]) hyp (fun x t ↦ by rw [frame,frame,map_zero,values,output])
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
  have first := singular k size G cub geff M sym rk.ge Q qh pos _ model ψ nt
  have second := regular k ((le_max_left ..).trans_lt char) G cub M sym rk Q qh a na radical c₀ (homogeneous_linearPullback _ ch) model ψ nt
  let S := {y : Vec k 9 | back (m:=6) (n:=3) y 0≠0}
  let keep := fun (_ _ : Vec k 9) (b r : k) ↦ b*r*(b+r)≠0
  have both : fitsFifth (n:=9) (fun z ↦ scalarPiece ψ G S keep (front z) (back z)) (K+C) (d+b) := by
    apply (fitsFifth_add nn cp first second).of_norm_le
    intro z
    let h := front (n:=9) z
    let w := back (m:=9) z
    let t := back (m:=6) (n:=3) h
    have parts := quadricCentre_original_partition G {y : Vec k 3 | y 0≠0} ψ (front (n:=3) h) (front (n:=3) w) t (back (m:=6) w)
    rw [show Fin.append (front (m:=6) (n:=3) h) t=h from Fin.append_castAdd_natAdd,
      show Fin.append (front (m:=6) (n:=3) w) (back (m:=6) (n:=3) w)=w from Fin.append_castAdd_natAdd] at parts
    change ‖scalarPiece ψ G S keep h w‖≤‖(if t 0=0 then 0 else _) + _‖
    rw [show scalarPiece ψ G S keep h w=_ from parts]
    by_cases zero : t 0=0
    · rw [ite_eq_left zero,quadricZeroCentre_standard_noNormalShift G ψ _ _ t _ zero]
    · rw [ite_eq_right zero]
  have raised := lift k L.toLinearMap L.surjective ψ nt G S ∅ keep (K+C) (add_nonneg nn cp)
    (by simpa only [Set.mem_empty_iff_false,ite_false] using both)
  have mask : {x | geomGrid O x}=L.toLinearMap ⁻¹' S := by
    ext x
    change (x∉planeFieldPoints k (baseSpace H)) ↔ Fin.append (T x).1 (T x).2 ((0:Fin 3).natAdd 6)≠0
    rw [show planeFieldPoints k (baseSpace H)=H from planeFieldPoints_extension H,Fin.append_right,hyp]
  rw [mask]
  apply (raised.enlarge (le_max_right ..)).of_norm_le
  intro z
  rw [←eq]
  by_cases gone : geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) <;> simp [gone,keep]

end DimensionGrowth
