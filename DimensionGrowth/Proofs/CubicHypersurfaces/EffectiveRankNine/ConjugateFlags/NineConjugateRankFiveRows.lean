/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.ConjugateFlags.NineConjugateOriginalRows
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SevenVariables.SevenPencilHighRankOffAxis
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricSplitIntrinsicRows
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourierRows
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricMarkedEndpointAdmissible
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates

/-! Rank-five shared-root flags over the original residue field.
Both terms use the marked hyperplane at the two endpoints. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth
open MovingRadical

theorem nineConjugateRankFive_originalRows (projection : Claim.projectScalarStrata) :
    ∃ (C : ℝ) (b p₀ : ℕ),0≤C ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] [NeZero (2:Alg k)],
      p₀<ringChar k → 7≤Fintype.card k → ∀ (F : Poly k 9),F.IsHomogeneous 3 → effective F=9 →
      ∀ (H : Submodule k (Vec k 9)) (A S : Submodule (Alg k) (Vec (Alg k) 9)),
      normalFlag (geometric F) A S (baseSpace H) 5 → finrank (Alg k) S+3=9 → nineConjugateSharedRootFlag F H S →
      let O := {x : Vec (Alg k) 9 | x∉baseSpace H}
      admissibleOpen (baseSpace H) O b ∧ ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (n:=9) (fun z ↦
        if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
          scalarPiece ψ F {x | geomGrid O x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) C b := by
  obtain ⟨C,b,p,nC,regular⟩ := Pencil.sevenPencil_highRankOffAxisRows projection
  obtain ⟨A,d,singular⟩ := quadricSharedRoot_hyperplaneAndZero_original 7 (by decide)
  obtain ⟨j,lift⟩ := fitsFifth_scalarPiece_surjectivePullback 9 9 b
  refine ⟨(A+2)+C,max 13 (d+j),p,by positivity,?_⟩
  intro k _ _ _ _ _ char size F hom full H A₀ S flag width branch O
  have adm := quadricMarkedEndpointOpen_admissible hom full flag width none
  have plain : quadricEndpointOpen (geometric F) A₀ (baseSpace H) 5=O := by
    ext u
    exact ⟨And.left,fun off ↦ ⟨off,fun _ bad ↦ (by decide : (5:ℕ)≠4) bad |>.elim⟩⟩
  have mask : {x | geomGrid O x}={x : Vec k 9 | x∉H} := by
    ext x
    exact not_congr (SetLike.ext_iff.mp (show planeFieldPoints k (baseSpace H)=H from planeFieldPoints_extension H) x)
  rw [show quadricMarkedEndpointOpen (geometric F) A₀ S (baseSpace H) 5 none=O from plain] at adm
  obtain ⟨cx,W,m,len,hw,cut,stable⟩ := adm
  refine ⟨⟨cx.enlarge (le_max_left ..),W,m,len.trans (le_max_left ..),hw,cut,stable⟩,?_⟩
  intro ψ nt
  obtain ⟨nonsplit,E,T,tensor,zero⟩ := branch
  obtain ⟨_,_,all⟩ := singular k (by omega) hom full flag width tensor zero nonsplit (Or.inl (by decide))
  have first := (all ψ nt).2
  rw [plain,mask] at first
  obtain ⟨D,V,L,N,J,P,desc,ran,frame,hit,model,iso,ker,two,_,ranks,inj,polar,S',inter,_⟩ :=
    quadricSharedRoot_groundPencil_withFlagData hom flag width tensor zero nonsplit (m:=7) rfl
  have inside : S≤baseSpace L.range := by rw [ran,desc];exact (sharedRootTensor_dimensions tensor).1
  let q : Vec k 2 := ![1,0]
  have q₀ : q 0≠0 := one_ne_zero
  have off : N q∉H := fun h ↦ q₀ ((hit 0 q).mp (by rwa [frame,map_zero,zero_add]))
  have atq : P.matrix q=P.M₀ := by simp [Pencil.matrix,q]
  have dim := sharedRootPencil_commonRadical_finrank_le hom flag L inj inside (N q) off P (atq ▸ polar q)
    (fun x z ↦ by
      have hx : extendVec (algebraMap k (Alg k)) (L x)∈baseSpace D := Submodule.subset_span ⟨_,(iso x).mp z,rfl⟩
      exact (show _∈S⊓S' from inter ▸ hx).1)
  have anis (v : Vec k 7) (z : quad P.M₁ v=0) : P.M₁ *ᵥ v=0 := by
    change v∈P.M₁.mulVecLin.ker
    rw [ker]
    exact (iso v).mp z
  let K := J.symm.trans (splitEndpointCoordinates k 7 2).symm
  let G := linearPullback K.symm.toLinearMap F
  have eq : F=linearPullback K.toLinearMap G := frame_inverse_pullback K F
  have eff : effective G=9 := le_antisymm (effective_le_variables G)
    (full.symm.le.trans (eq ▸ effective_pullback_le_effective K.toLinearMap G))
  have kg (x t) : K.symm (Fin.append x t)=J (x,t) := by
    change J (splitEndpointCoordinates k 7 2 ((splitEndpointCoordinates k 7 2).symm (x,t)))=_
    rw [LinearEquiv.apply_symm_apply]
  have std (x t) : eval (Fin.append x t) G=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C := by
    rw [show G=_ from rfl,eval_linearPullback,show K.symm.toLinearMap (Fin.append x t)=J (x,t) from kg x t,model]
  have hyper (v : Vec k 9) : v∈H ↔ back (m:=7) (n:=2) (K v) 0=0 := by
    have hv := hit (J.symm v).1 (J.symm v).2
    rw [Prod.mk.eta,LinearEquiv.apply_symm_apply] at hv
    exact hv.trans ((congrArg (·=0) (Fin.append_right (J.symm v).1 (J.symm v).2 0)).symm.to_iff)
  let Q := {v : Vec k 9 | back (m:=7) (n:=2) v 0≠0}
  let keep (h x : Vec k 9) (a r : k) := a*r*(a+r)≠0 ∧ back (m:=7) (n:=2) (x+(r/(a+r)) • h) 0≠0
  have table := regular k char size P G (homogeneous_linearPullback _ hom) eff std two anis (by omega)
    (fun t ht ↦ (ranks t ht).1) ψ nt
  have lifted := lift k K.toLinearMap K.surjective ψ nt G Q {0} keep C nC
    (by simpa only [genericPart,Q,keep,Set.mem_singleton_iff] using table)
  have hitQ : {x : Vec k 9 | x∉H}=K.toLinearMap ⁻¹' Q := by ext x;exact (hyper x).not
  let outside (h x : Vec k 9) (a r : k) := a*r*(a+r)≠0 ∧ x+(r/(a+r)) • h∉H
  have conditions : outside=(fun h x ↦ keep (K.toLinearMap h) (K.toLinearMap x)) := by
    funext h x a r
    simp only [outside,hyper,keep,map_add,map_smul,LinearEquiv.coe_toLinearMap]
  let gone (z : Vec k (9+9)) := geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z)
  have second : fitsFifth (n:=9) (fun z ↦ if gone z then 0 else
      scalarPiece ψ F {x | x∉H} outside (front z) (back z)) C j := by
    rw [hitQ,conditions,eq]
    apply lifted.of_norm_le
    intro z
    by_cases hidden : gone z
    · simp [hidden]
    have nz : K (front z)≠0 := fun hz ↦ hidden (by
      change geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z)
      rw [show front (m:=9) (n:=9) z=0 from K.map_eq_zero_iff.mp hz]
      change extendVec (algebraMap k (Alg k)) (0:Vec k 9)∈sectionVertexSpace (geometric F) (baseSpace H)
      rw [show extendVec (algebraMap k (Alg k)) (0:Vec k 9)=0 from funext fun _ ↦ map_zero _]
      exact Submodule.zero_mem _)
    simp only [hidden,ite_false,Set.mem_singleton_iff,LinearEquiv.coe_toLinearMap,nz,le_refl]
  have combined := fitsFifth_add (by positivity : (0:ℝ)≤(A+2)) nC first second
  rw [mask]
  apply (combined.enlarge (le_max_right ..)).of_norm_le
  intro z
  by_cases hidden : gone z
  · simp [hidden,gone]
  change _≤‖(if gone z then 0 else _)+(if gone z then 0 else _)‖
  simp only [show ¬geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) from hidden,hidden,ite_false]
  refine le_of_eq (congrArg norm ?_)
  simp only [outside,scalarPiece,phaseSum,←mul_add,←Finset.sum_add_distrib,Set.mem_ofPred_eq]
  apply congrArg _
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases on : x+(r/(a+r)) • front z∈H <;> simp [on]

end DimensionGrowth
