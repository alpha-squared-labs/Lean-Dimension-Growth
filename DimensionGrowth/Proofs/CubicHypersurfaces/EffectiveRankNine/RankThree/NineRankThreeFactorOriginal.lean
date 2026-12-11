/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeFactorRows
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricSingleFactorDescent
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricSplitIntrinsicRows
import all DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricGroundFlagRows
import all DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricMarkedEndpointAdmissible
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricResidueFlagDescent
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagBlockFrame
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourierRows
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryVertexQuotient

/-! Transport the rank-three common-factor rows along the exact normal
frame, using the original descended factors and the original grid. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

set_option maxHeartbeats 700000 in
theorem nineRankThree_factor_originalRows (gauss : Claim.quadraticAndScalarSums) :
    ∃ (C : ℝ) (b p₀ : ℕ),0≤C ∧
    ∀ (k : Type) [Field k] [Fintype k] [IsGalois k (Alg k)] [NeZero (2:k)] [NeZero (3:k)] [NeZero (2:Alg k)],
    p₀<ringChar k → 3<Fintype.card k → ∀ (F : Poly k 9),F.IsHomogeneous 3 → effective F=9 →
    ∀ (H S : Submodule k (Vec k 9)) (A J : Submodule (Alg k) (Vec (Alg k) 9)),
    normalFlag (geometric F) A (baseSpace S) (baseSpace H) 3 → finrank k S=6 →
    (∃ d∈baseSpace S,∃ x∈baseSpace H,eval x (polar (geometric F) d)≠0) →
    finrank (Alg k) J+1=9 → (∀ a∈A,∀ x∈J,eval x (polar (geometric F) a)=0) →
    let O := {x : Vec (Alg k) 9 | x∉baseSpace H ∧ x∉J}
    admissibleOpen (baseSpace H) O b ∧ ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (fun z : Vec k (9+9) ↦
      if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
        scalarPiece ψ F {x | geomGrid O x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) C b := by
  obtain ⟨C,b,p₀,cp,rows⟩ := QuadricRegularFactor.rankThree_factor_nonopposite gauss
  obtain ⟨j,lift⟩ := fitsFifth_scalarPiece_surjectivePullback 9 9 b
  refine ⟨C,max 13 j,p₀,cp,?_⟩
  intro k _ _ _ _ _ _ char size F hom full H S A J flag width active jdim factor O
  have geomWidth : finrank (Alg k) (baseSpace S)+3=9 := by rw [baseSpace_finrank,width]
  have rad : finrank (Alg k) A=3 := by obtain ⟨_,_,_,_,_,_,_,_,_,_,d⟩ := flag;omega
  obtain ⟨f,desc,nf,sub⟩ := quadricGroundCommonFactor_of_descendedSpan hom full flag geomWidth rad jdim factor
  have adm : admissibleOpen (baseSpace H) O 13 := by
    apply admissible_of_planes [baseSpace H,J] (by simp) (by change 2≤3;decide) _ _ _
    · intro W hw
      rcases List.mem_cons.mp hw with rfl|last
      · exact flag.2.2.1
      · obtain rfl := List.mem_singleton.mp last
        exact jdim
    · ext x
      simp [O]
    · intro σ x
      have stable (W : Submodule k (Vec k 9)) :
          extendVec σ.toRingHom x∈baseSpace W ↔ x∈baseSpace W := by
        have eq : extendVec σ.toRingHom '' (baseSpace W : Set (Vec (Alg k) 9))=baseSpace W :=
          congrArg SetLike.coe (geometricPlaneAction_baseSpace σ W)
        constructor
        · intro h
          change extendVec σ.toRingHom x∈(baseSpace W : Set (Vec (Alg k) 9)) at h
          rw [←eq] at h
          obtain ⟨y,hy,ev⟩ := h
          exact (funext fun i ↦ σ.injective (congrFun ev i) : y=x) ▸ hy
        · intro h
          change extendVec σ.toRingHom x∈(baseSpace W : Set (Vec (Alg k) 9))
          rw [←eq]
          exact ⟨x,h,rfl⟩
      change (extendVec σ.toRingHom x∉baseSpace H ∧ extendVec σ.toRingHom x∉J) ↔ x∉baseSpace H ∧ x∉J
      rw [←desc,stable H,stable f.ker]
  obtain ⟨cx,V,m,len,vH,cut,galois⟩ := adm
  refine ⟨⟨cx.enlarge (le_max_left ..),V,m,len.trans (le_max_left ..),vH,cut,galois⟩,?_⟩
  intro ψ nt
  obtain ⟨D,ground⟩ := normalFlag_ground_of_span hom flag
  obtain ⟨E,M,B,c,sym,rank,bh,ch,span,hyper,model,output,radical⟩ := normalFlag_quadricBlockFrame_radical hom ground width
  let T := E.trans (splitEndpointCoordinates k 6 3).symm
  let G := linearPullback T.symm.toLinearMap F
  have eq : F=linearPullback T.toLinearMap G := frame_inverse_pullback T F
  have cub := homogeneous_linearPullback T.symm.toLinearMap hom
  have eff : effective G=9 := le_antisymm (effective_le_variables G)
    (full.symm.le.trans (eq ▸ effective_pullback_le_effective T.toLinearMap G))
  have std (x : Vec k 6) (t : Vec k 3) : eval (Fin.append x t) G=quadricZeroCentreModel M B (fun s ↦ eval s c) x t := by
    have pre : T.symm (Fin.append x t)=E.symm (x,t) := by
      change E.symm ((splitEndpointCoordinates k 6 3) ((splitEndpointCoordinates k 6 3).symm (x,t)))=_
      rw [LinearEquiv.apply_symm_apply]
    rw [show G=_ from rfl,eval_linearPullback,show T.symm.toLinearMap (Fin.append x t)=E.symm (x,t) from pre,model]
  let l := f.comp (E.symm.toLinearMap.comp (LinearMap.inr k (Vec k 6) (Vec k 3)))
  have frame (x : Vec k 9) : f x=l (E x).2 := by
    have killed : f (E.symm ((E x).1,0))=0 := sub ((span _).mpr (by simp))
    have split : E.symm ((E x).1,0)+E.symm (0,(E x).2)=x := by rw [←map_add];simp
    calc
      f x = f (E.symm ((E x).1,0)+E.symm (0,(E x).2)) := congrArg f split.symm
      _ = l (E x).2 := by rw [map_add,killed,zero_add];rfl
  have nl : l≠0 := fun e ↦ nf (LinearMap.ext fun x ↦ (frame x).trans (DFunLike.congr_fun e _))
  have common (d : Vec k 6) (hd : M*ᵥd=0) (t : Vec k 3) (ht : l t=0) :
      d ⬝ᵥ quadricZeroCentreOutputs B t=0 := by
    have inA := groundHessian_mem_radical hom flag ((span (E.symm (d,0))).mpr (by simp)) (radical d hd)
    have inJ : extendVec (algebraMap k (Alg k)) (E.symm (0,t))∈J :=
      desc ▸ Submodule.subset_span ⟨_,(show E.symm (0,t)∈f.ker from ht),rfl⟩
    rw [←output]
    apply (map_eq_zero (algebraMap k (Alg k))).mp
    rw [evalPolar_extension]
    exact factor _ inA _ inJ
  have ess := quadricZeroCentre_tangentEssential_of_effective size G cub eff M sym B _ std
  obtain ⟨L,kill,out⟩ := QuadricRegularFactor.coordinates_of_common_zero_of_three_radicals M sym (by omega) B bh ess l nl common
  have pos := blockOutput_positive hom ground (normalFlag_positive_ground hom ground.2.1 active) E B span hyper output
  let Q := {x : Vec k 9 | (back (m:=6) (n:=3) x) 0≠0 ∧ l (back (m:=6) x)≠0}
  let keep := fun (_ _ : Vec k 9) (a r : k) ↦ a*r*(a+r)≠0
  have table := rows k char size G cub eff M sym rank B bh pos c ch std l L nl kill out ψ nt
  have lifted := lift k T.toLinearMap T.surjective ψ nt G Q ∅ keep C cp
    (by simpa only [Set.mem_empty_iff_false,ite_false,Q,keep,Set.mem_ofPred_eq] using table)
  have grid : {x | geomGrid O x}=T.toLinearMap ⁻¹' Q := by
    ext x
    have last : back (m:=6) (T x)=(E x).2 := by funext i;exact Fin.append_right ..
    have hTest : geomGrid (baseSpace H : Set _) x ↔ x∈H :=
      SetLike.ext_iff.mp (show planeFieldPoints k (baseSpace H)=H from planeFieldPoints_extension H) x
    have mark : geomGrid (J : Set _) x ↔ f x=0 :=
      SetLike.ext_iff.mp (show planeFieldPoints k J=f.ker from desc ▸ planeFieldPoints_extension f.ker) x
    change (¬geomGrid (baseSpace H : Set _) x ∧ ¬geomGrid (J : Set _) x) ↔
      (back (m:=6) (n:=3) (T x)) 0≠0 ∧ l (back (m:=6) (T x))≠0
    rw [last,hTest,mark,hyper,frame]
  rw [grid]
  apply ((lifted.enlarge (le_max_right ..)).of_norm_le)
  intro z
  rw [←eq]
  by_cases gone : geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) <;> simp [gone,keep]

end DimensionGrowth
