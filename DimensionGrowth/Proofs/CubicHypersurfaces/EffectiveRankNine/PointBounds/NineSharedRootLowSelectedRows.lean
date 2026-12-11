/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SevenVariables.SevenPencilSelectedRows
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SevenVariables.SevenPencilMarkedPolynomialOpen
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Radicals.QuadricSharedRootMarkedTwist
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Radicals.QuadricSharedRootGroundPencil
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricSplitIntrinsicRows
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourierRows
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricHighRankOriginal

/-! The nonsplit shared-root flag at transverse ranks three and four
in nine effective variables, with a single admissible open for all characters. -/
public noncomputable section
open Module MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth
open Pencil

theorem nineSharedRoot_lowSelectedOriginalRows (projection : Claim.projectScalarStrata) :
    ∃ (A : ℝ) (B p : ℕ),0≤A ∧ ∀ (k : Type) [Field k] [Fintype k] [IsGalois k (Alg k)]
    [NeZero (2:k)] [NeZero (3:k)] [NeZero (2:Alg k)],p<ringChar k →
    ∀ {F : Poly k 9},F.IsHomogeneous 3 → effective F=9 →
    ∀ {H : Submodule k (Vec k 9)} {D E S T : Submodule (Alg k) (Vec (Alg k) 9)} {R : ℕ},
    normalFlag (geometric F) D S (baseSpace H) R → finrank (Alg k) S+3=9 →
    sharedRootTensorFlag (geometric F) E S T (baseSpace H) → (∀ v∈T,eval v (geometric F)=0) →
    (¬∃ U : Submodule k (Vec k 9),baseSpace U=S) → 3≤R → R<5 →
    ∃ O : Set (Vec (Alg k) 9),admissibleOpen (baseSpace H) O B ∧ ∀ (ψ : AddChar k ℂ),ψ≠1 →
      fitsFifth (n:=9) (fun z ↦ if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
        scalarPiece ψ F {x | geomGrid O x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) A B := by
  obtain ⟨A,b,p,nn,table⟩ := sevenPositive_selectedRows projection
  obtain ⟨B,lift⟩ := fitsFifth_scalarPiece_surjectivePullback 9 9 b
  refine ⟨A,max B 21,max p 7,nn,?_⟩
  intro k _ _ _ _ _ _ char F hom full H D E S T R flag width tensor zero nonsplit low high
  have card : 7≤Fintype.card k := ((le_max_right p 7).trans_lt char).le.trans
    (Nat.le_of_dvd Fintype.card_pos ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
  obtain ⟨V₀,V,L,N,J,P,_,ran,frame,mask,model,iso,ker,two,_,ranks,inj,_,S',ds,_⟩ :=
    quadricSharedRoot_groundPencil_withFlagData hom flag width tensor zero nonsplit (m:=7) rfl
  have common : baseSpace (P.M₁.mulVecLin.ker.map L)≤S := by
    have sub : P.M₁.mulVecLin.ker.map L≤V₀ := by rw [ker,Submodule.map_comap_eq];exact inf_le_right
    exact (Submodule.span_mono (Set.image_mono sub) : baseSpace (P.M₁.mulVecLin.ker.map L)≤baseSpace V₀).trans
      (show baseSpace V₀≤S by rw [ds];exact inf_le_left)
  have active := quadricSharedRoot_markedTwist hom width tensor rfl L N J P inj frame mask model two common
  have anis (v : Vec k 7) (z : quad P.M₁ v=0) : P.M₁ *ᵥ v=0 := by
    change v∈P.M₁.mulVecLin.ker
    rw [ker];exact (iso v).mp z
  have floor (t : Vec k 2) (off : t 0≠0) := low.trans (ranks t off).1
  obtain ⟨s,off,_,dim,_⟩ := pencil_anisotropicAxis_peak P card
    ⟨![1,0],by have h := floor ![1,0] (by simp);omega⟩ anis
  have bound := (ranks s off).2
  have pos : 0<finrank k P.commonRadical := by omega
  let e := splitEndpointCoordinates k 7 2
  let K := J.symm.trans e.symm
  let G := linearPullback K.symm.toLinearMap F
  have eq : F=linearPullback K.toLinearMap G := frame_inverse_pullback K F
  have eff : effective G=9 := le_antisymm (effective_le_variables G)
    (full.symm.le.trans (eq ▸ effective_pullback_le_effective K.toLinearMap G))
  have kg (x t) : K.symm (Fin.append x t)=J (x,t) := by
    change J (e (e.symm (x,t)))=_
    rw [LinearEquiv.apply_symm_apply]
  have std (x t) : eval (Fin.append x t) G=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C := by
    rw [show G=_ from rfl,eval_linearPullback,show K.symm.toLinearMap (Fin.append x t)=J (x,t) from kg x t,model]
  obtain ⟨d,D₁,dp,cap,dh,nz,van,rows⟩ := table k ((le_max_left ..).trans_lt char) card P G
    (homogeneous_linearPullback _ hom) eff std two anis active pos floor
  let Q := (LinearMap.snd k (Vec k 7) (Vec k 2)).comp J.symm.toLinearMap
  have onto : Function.Surjective Q := (LinearMap.snd_surjective (R:=k) (M:=Vec k 7) (M₂:=Vec k 2)).comp J.symm.surjective
  have hyper (x : Vec k 9) : x∈H ↔ Q x 0=0 := by
    change x∈H ↔ (J.symm x).2 0=0
    simpa only [Prod.mk.eta,LinearEquiv.apply_symm_apply] using mask (J.symm x).1 (J.symm x).2
  obtain ⟨O,⟨cx,W,mem,len,dims,cut,stable⟩,grid⟩ := markedBinaryPolynomialOpen Q onto H hyper D₁ dp dh nz van
  refine ⟨O,⟨cx.enlarge (by omega),W,mem,by omega,dims,cut,stable⟩,?_⟩
  intro ψ nt
  let U := {t : Vec k 9 | eval (back (m:=7) t) D₁≠0}
  have endpoint : {x | geomGrid O x}=K.toLinearMap ⁻¹' U := by
    ext x
    change geomGrid O x ↔ eval (back (m:=7) (K x)) D₁≠0
    rw [show back (m:=7) (n:=2) (K x)=Q x from funext fun i ↦ Fin.append_right _ _ i,grid]
  let keep (_ _ : Vec k 9) (a r : k) := a*r*(a+r)≠0
  have raised := lift k K.toLinearMap K.surjective ψ nt G U {0} keep A nn
    (by simpa only [Set.mem_singleton_iff] using rows ψ nt)
  rw [endpoint]
  apply (raised.enlarge (le_max_left ..)).of_norm_le
  intro z
  by_cases gone : geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z)
  · simp [gone]
  · have nonzero : K (front z)≠0 := fun zero ↦ gone (by
      rw [K.map_eq_zero_iff.mp zero]
      change extendVec (algebraMap k (Alg k)) (0 : Vec k 9)∈sectionVertexSpace (geometric F) (baseSpace H)
      rw [show extendVec (algebraMap k (Alg k)) (0 : Vec k 9)=0 from funext fun _ ↦ map_zero _]
      exact Submodule.zero_mem _)
    simp only [gone,ite_false,Set.mem_singleton_iff,LinearEquiv.coe_toLinearMap,nonzero,←eq,keep,le_refl]

end DimensionGrowth
