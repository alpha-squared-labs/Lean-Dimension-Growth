/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilPositiveOffAxisRows
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricNormalEndpointDivisor
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Radicals.QuadricSharedRootZeroCentre
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Radicals.QuadricSharedRootDeletedRay
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalEndpointOpen
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricSplitIntrinsicRows
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourierRows
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricHighRankOriginal
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFullRow
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.SectionVertexDescent

/-! The remaining nonsplit shared-root flags have a positive common
radical. Low silent rays in the ten-variable rank-four flag already lie
in the prescribed endpoint deletion. -/
public noncomputable section
open Matrix MvPolynomial Module
open scoped Classical
namespace DimensionGrowth
open MovingEightPair MovingRadical RegularRadical Pencil

theorem quadricSharedRoot_positiveOriginalRows (m : ℕ) (wide : 8≤ m) :
    ∃ A B : ℕ,∀ (k : Type) [Field k] [Fintype k] [IsGalois k (Alg k)] [NeZero (2:k)] [NeZero (3:k)] [NeZero (2:Alg k)],
    m≤Fintype.card k → 3≤Fintype.card k → ∀ {F : Poly k (m+2)},F.IsHomogeneous 3 → effective F=m+2 →
    ∀ {H : Submodule k (Vec k (m+2))} {D E S T : Submodule (Alg k) (Vec (Alg k) (m+2))} {R : ℕ},
    normalFlag (geometric F) D S (baseSpace H) R → finrank (Alg k) S+3=m+2 →
    sharedRootTensorFlag (geometric F) E S T (baseSpace H) → (∀ v∈T,eval v (geometric F)=0) →
    (¬∃ U : Submodule k (Vec k (m+2)),baseSpace U=S) → 3≤R → R+2< m → (R=4 → m=8) →
    ∀ (ψ : AddChar k ℂ),ψ≠1 →
    fitsFifth (n:=m+2) (fun z ↦ if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
      scalarPiece ψ F {x | geomGrid (quadricEndpointOpen (geometric F) D (baseSpace H) R) x}
        (fun _ _ b r ↦ b*r*(b+r)≠0) (front z) (back z)) A B := by
  obtain ⟨a,b,axis⟩ := quadricSharedRoot_hyperplaneAndZero_original m (by omega)
  obtain ⟨C,B,table⟩ := pencil_positiveOffAxis_rows m (m+2+4) wide
  obtain ⟨b',lift⟩ := fitsFifth_scalarPiece_surjectivePullback (m+2) (m+2) B
  refine ⟨a+2+C,b+b',?_⟩
  intro k _ _ _ _ _ _ size card F hom full H D E S T R flag width tensor zero nonsplit low hi four ψ nt
  obtain ⟨_,_,sing⟩ := axis k card hom full flag width tensor zero nonsplit (Or.inr wide)
  have on := (sing ψ nt).2
  obtain ⟨_,V,L,N,J,P,desc,ran,frame,mask,model,iso,ker,two,_,ranks,_,diag,S',_,total⟩ :=
    quadricSharedRoot_groundPencil_withFlagData hom flag width tensor zero nonsplit (m:=m) rfl
  obtain ⟨O,opens,radial,off⟩ := quadricSharedRoot_endpointNormalMask hom full flag width tensor zero nonsplit desc L N J ran frame mask
  let M : MaskedRay.EndpointOpen k := ⟨(·∈O),fun yes ↦ (off 0 yes) rfl,fun t c nc ↦ radial c nc t⟩
  let W := {x | geomGrid (quadricEndpointOpen (geometric F) D (baseSpace H) R) x}
  by_cases has : ∃ t,M.test t
  swap
  · have empty : W=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x yes
      change geomGrid (quadricEndpointOpen (geometric F) D (baseSpace H) R) x at yes
      apply has
      exact ⟨(J.symm x).2,(opens (J.symm x).1 (J.symm x).2).mp (by simpa only [Prod.mk.eta,LinearEquiv.apply_symm_apply] using yes)⟩
    apply ((on.enlarge (Nat.le_add_right ..)).monoConstant (by push_cast;exact le_add_of_nonneg_right (Nat.cast_nonneg C) : (a:ℝ)+2≤(a+2+C:ℕ))).of_norm_le
    intro z
    change ‖if _ then 0 else scalarPiece ψ F W _ (front z) (back z)‖≤_
    rw [empty]
    simp [scalarPiece,phaseSum,appendMask]
  have div := normalEndpoint_rayDivisor (quadricMarkedEndpointOpen_admissible hom full flag width none) N M (fun t ↦ by
    change t∈O ↔ geomGrid (quadricEndpointOpen (geometric F) D (baseSpace H) R) (N t)
    simpa only [frame,map_zero,zero_add] using (opens 0 t).symm) has
  let e := splitEndpointCoordinates k m 2
  let K := J.symm.trans e.symm
  let G := linearPullback K.symm.toLinearMap F
  have eq : F=linearPullback K.toLinearMap G := frame_inverse_pullback K F
  have eff : effective G=m+2 := le_antisymm (effective_le_variables G)
    (full.symm.le.trans (eq ▸ effective_pullback_le_effective K.toLinearMap G))
  have kg (x t) : K.symm (Fin.append x t)=J (x,t) := by
    change J (e (e.symm (x,t)))=_
    rw [LinearEquiv.apply_symm_apply]
  have std (x t) : eval (Fin.append x t) G=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C := by
    rw [show G=_ from rfl,eval_linearPullback,show K.symm.toLinearMap (Fin.append x t)=J (x,t) from kg x t,model]
  have cub := homogeneous_linearPullback K.symm.toLinearMap hom
  have anis (v : Vec k m) (z : quad P.M₁ v=0) : P.M₁ *ᵥ v=0 := by
    change v∈P.M₁.mulVecLin.ker
    rw [ker];exact (iso v).mp z
  obtain ⟨s,ns,_,dim,_⟩ := pencil_anisotropicAxis_peak P size
    ⟨![1,0],by have h := (ranks ![1,0] (by simp)).1;omega⟩ anis
  have cap := (ranks s ns).2
  have pos : 0<finrank k P.commonRadical := by omega
  have condition (γ : Point k 2) (nq : γ.rep 0≠0) :
      radicalRestriction (P.matrix γ.rep) (fun i ↦ eval γ.rep (P.b i))≠0 ∨ 5≤(P.matrix γ.rep).rank ∨ γ∈MaskedRay.deletedDirections M := by
    by_cases silent : radicalRestriction (P.matrix γ.rep) (fun i ↦ eval γ.rep (P.b i))=0
    swap
    · exact Or.inl silent
    by_cases large : 5≤(P.matrix γ.rep).rank
    · exact Or.inr (Or.inl large)
    have rk := (ranks γ.rep nq).1
    have small := pencil_commonRadical_dim_atSilent P cub eff std γ.rep nq (fun v hv ↦ by
      have rad := (iInf_le (fun t : Vec k 2 ↦ (P.matrix t).mulVecLin.ker) γ.rep) hv
      rw [RegularRadical.output_eval]
      exact DFunLike.congr_fun silent ⟨v,rad⟩)
    have r4 : R=4 := by omega
    obtain rfl : m=8 := four r4
    subst R
    have sub : S≤baseSpace L.range := by rw [ran,desc,←total];exact le_sup_left
    exact Or.inr (Or.inr ((MaskedRay.mem_deletedDirections M γ).mpr (fun kept ↦
      quadricSharedRoot_rankFour_deletedRay card hom flag width L N J P frame mask model diag sub γ.rep nq (by omega) silent ((opens 0 γ.rep).mpr kept))))
  have rows := table k card size P G cub eff std two anis pos (fun t h ↦ low.trans (ranks t h).1) M div condition ψ nt
  let Q := {y : Vec k (m+2) | back (m:=m) (n:=2) y∈O}
  have normal (x : Vec k (m+2)) : back (m:=m) (n:=2) (K x)=(J.symm x).2 := funext fun i ↦ Fin.append_right _ _ i
  have maskEq : W=K.toLinearMap ⁻¹' Q := by
    ext x
    change geomGrid (quadricEndpointOpen (geometric F) D (baseSpace H) R) x ↔ back (m:=m) (n:=2) (K x)∈O
    rw [normal,←opens (J.symm x).1 (J.symm x).2,Prod.mk.eta,LinearEquiv.apply_symm_apply]
  have htest (x : Vec k (m+2)) : x∈H ↔ back (m:=m) (n:=2) (K x) 0=0 := by
    rw [normal]
    simpa only [Prod.mk.eta,LinearEquiv.apply_symm_apply] using mask (J.symm x).1 (J.symm x).2
  let keep (h x : Vec k (m+2)) (b r : k) := b*r*(b+r)≠0 ∧ back (m:=m) (n:=2) (x+(r/(b+r)) • h) 0≠0
  let outside (h x : Vec k (m+2)) (b r : k) := b*r*(b+r)≠0 ∧ x+(r/(b+r)) • h∉H
  have offEq : outside=(fun h x ↦ keep (K.toLinearMap h) (K.toLinearMap x)) := by
    funext h x b r
    simp only [outside,htest,keep,map_add,map_smul,LinearEquiv.coe_toLinearMap]
  have raised := lift k K.toLinearMap K.surjective ψ nt G Q {0} keep C (Nat.cast_nonneg _) (by
    simpa only [Set.mem_singleton_iff,genericPart,M,Q,keep] using rows)
  let gone (z : Vec k ((m+2)+(m+2))) := geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z)
  have second : fitsFifth (n:=m+2) (fun z ↦ if gone z then 0 else scalarPiece ψ F W outside (front z) (back z)) C b' := by
    rw [maskEq,offEq]
    apply raised.of_norm_le
    intro z
    by_cases hidden : gone z
    · simp [hidden]
    · have nz : K (front z)≠0 := fun eq ↦ hidden (by
        have orig := K.map_eq_zero_iff.mp eq
        change geomGrid _ (front z)
        rw [orig]
        change extendVec (algebraMap k (Alg k)) (0 : Vec k (m+2))∈sectionVertexSpace (geometric F) (baseSpace H)
        rw [show extendVec (algebraMap k (Alg k)) (0 : Vec k (m+2))=0 from funext fun _ ↦ map_zero _]
        exact Submodule.zero_mem _)
      simp only [hidden,ite_false,Set.mem_singleton_iff,LinearEquiv.coe_toLinearMap,nz,←eq]
      exact le_rfl
  have combined := fitsFifth_add (by positivity : (0:ℝ)≤(a+2)) (Nat.cast_nonneg C) on second
  push_cast
  convert combined using 1
  funext z
  by_cases hidden : gone z
  · simp [show geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) from hidden,gone]
  simp only [show ¬geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) from hidden,hidden,ite_false]
  simp only [outside,W,scalarPiece,phaseSum,←mul_add,←Finset.sum_add_distrib,Set.mem_ofPred_eq]
  apply congrArg _
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hit : x+(r/(a+r)) • front z∈H <;> simp [hit]

end DimensionGrowth
