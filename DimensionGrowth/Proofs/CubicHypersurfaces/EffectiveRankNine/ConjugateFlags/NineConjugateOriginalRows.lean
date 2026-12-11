/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.Discriminants.SharedRootRegularPencil
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SevenVariables.SevenPencilHyperplaneRows
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Radicals.QuadricSharedRootZeroCentre
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.PointBounds.NineRankSixResidualPencil
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricSplitIntrinsicRows
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourierRows
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricMarkedEndpointAdmissible
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates

/-! All nonopposite pairs on the actual residue field for the quadric-span count in effective rank nine's
conjugate rank-six pencil. Both terms use the single marked hyperplane
at both endpoints and partition by membership of the barycentre in it. -/

public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem nineConjugate_regularOriginalRows (projection : Claim.projectScalarStrata) :
    ∃ (C : ℝ) (b p₀ : ℕ),0≤C ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] [NeZero (2:Alg k)],
      p₀<ringChar k → 7≤Fintype.card k → ∀ (F : Poly k 9),F.IsHomogeneous 3 →
      ∀ (H : Submodule k (Vec k 9)) (A S : Submodule (Alg k) (Vec (Alg k) 9)),
      normalFlag (geometric F) A S (baseSpace H) 6 → finrank (Alg k) S+3=9 → nineConjugateSharedRootFlag F H S →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (n:=9) (fun z ↦ scalarPiece ψ F {x | x∉H}
        (fun h x a r ↦ a*r*(a+r)≠0 ∧ x+(r/(a+r)) • h∉H) (front z) (back z)) C b := by
  obtain ⟨C,b,p,nn,rows⟩ := sevenPencil_hyperplaneRows projection
  obtain ⟨d,lift⟩ := fitsFifth_scalarPiece_surjectivePullback 9 9 b
  refine ⟨C,d,p,nn,?_⟩
  intro k _ _ _ _ _ char size F hom H A S flag width branch ψ nt
  obtain ⟨nonsplit,E,T,tensor,zero⟩ := branch
  obtain ⟨D,V,L,N,J,P,desc,ran,frame,mask,model,iso,_,two,_,ranks,inj,polar,S',inter,_⟩ :=
    quadricSharedRoot_groundPencil_withFlagData hom flag width tensor zero nonsplit (m:=7) rfl
  let q := (![1,0] : Vec k 2)
  have one : q 0≠0 := one_ne_zero
  have atq : P.matrix q=P.M₀ := by simp [Pencil.matrix,q]
  have inside : S≤baseSpace L.range := by rw [ran,desc];exact (sharedRootTensor_dimensions tensor).1
  have off : N q∉H := fun h ↦ one ((mask 0 q).mp (by rwa [frame,map_zero,zero_add]))
  have reg : P.regular := sharedRootPencil_sevenRegular hom flag width (by rw [Cardinal.mk_fintype];exact_mod_cast size)
    L inj inside (N q) off P (atq ▸ (ranks q one).1) (atq ▸ polar q) (fun x zero ↦ by
      have lift : extendVec (algebraMap k (Alg k)) (L x)∈baseSpace D := Submodule.subset_span ⟨_,(iso x).mp zero,rfl⟩
      exact (show _∈S⊓S' from inter ▸ lift).1)
  have axis (t : Vec k 2) (regt : Pencil.ZeroCentre.regularMember P t) : t 0≠0 := by
    intro z
    have high : (P.matrix t).rank=7 := by simpa using rank_of_det_ne_zero regt
    rw [Pencil.matrix,z,zero_smul,zero_add] at high
    by_cases u : t 1=0
    · simp [u] at high
    · rw [rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero u),two] at high
      contradiction
  let e := splitEndpointCoordinates k 7 2
  let K := J.symm.trans e.symm
  let G := linearPullback K.symm.toLinearMap F
  have eq : F=linearPullback K.toLinearMap G := frame_inverse_pullback K F
  have kg (x t) : K.symm (Fin.append x t)=J (x,t) := by
    change J (e (e.symm (x,t)))=_
    rw [LinearEquiv.apply_symm_apply]
  have std (x t) : eval (Fin.append x t) G=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C := by
    rw [show G=_ from rfl,eval_linearPullback,show K.symm.toLinearMap (Fin.append x t)=J (x,t) from kg x t,model]
  have hyper (v : Vec k 9) : v∈H ↔ back (m:=7) (n:=2) (K v) 0=0 := by
    have h := mask (J.symm v).1 (J.symm v).2
    rw [Prod.mk.eta,LinearEquiv.apply_symm_apply] at h
    exact h.trans ((congrArg (·=0) (Fin.append_right (J.symm v).1 (J.symm v).2 0)).symm.to_iff)
  let Q := {v : Vec k 9 | back (m:=7) (n:=2) v 0≠0}
  let keep (h x : Vec k 9) (a r : k) := a*r*(a+r)≠0 ∧ back (m:=7) (n:=2) (x+(r/(a+r)) • h) 0≠0
  have table := rows k char G P (homogeneous_linearPullback _ hom) reg axis (fun t ht ↦ (ranks t ht).1) std ψ nt
  have lifted := lift k K.toLinearMap K.surjective ψ nt G Q ∅ keep C nn (by simpa [Q,keep] using table)
  simp only [Set.mem_empty_iff_false,ite_false] at lifted
  have hit : {x : Vec k 9 | x∉H}=K.toLinearMap ⁻¹' Q := by ext x;exact (hyper x).not
  have conditions : (fun h x (a r : k) ↦ a*r*(a+r)≠0 ∧ x+(r/(a+r)) • h∉H)=
      (fun h x ↦ keep (K.toLinearMap h) (K.toLinearMap x)) := by
    funext h x a r
    simp only [hyper,keep,map_add,map_smul,LinearEquiv.coe_toLinearMap]
  rwa [eq,hit,conditions]

theorem nineConjugateSharedRootFlag_originalRows (projection : Claim.projectScalarStrata) :
    ∃ (C : ℝ) (b p₀ : ℕ),0≤C ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] [NeZero (2:Alg k)],
      p₀<ringChar k → 7≤Fintype.card k → ∀ (F : Poly k 9),F.IsHomogeneous 3 → effective F=9 →
      ∀ (H : Submodule k (Vec k 9)) (A S : Submodule (Alg k) (Vec (Alg k) 9)),
      normalFlag (geometric F) A S (baseSpace H) 6 → finrank (Alg k) S+3=9 → nineConjugateSharedRootFlag F H S →
      let O := {x : Vec (Alg k) 9 | x∉baseSpace H}
      admissibleOpen (baseSpace H) O b ∧ ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (n:=9) (fun z ↦
        if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
          scalarPiece ψ F {x | geomGrid O x} (fun _ _ a r ↦ a*r*(a+r)≠0) (front z) (back z)) C b := by
  obtain ⟨C,b,p,nn,regular⟩ := nineConjugate_regularOriginalRows projection
  obtain ⟨A,d,singular⟩ := quadricSharedRoot_hyperplaneAndZero_original 7 (by decide)
  refine ⟨(A+2)+C,max 13 (d+b),p,by positivity,?_⟩
  intro k _ _ _ _ _ char size F hom eff H D S flag width branch O
  have adm := quadricMarkedEndpointOpen_admissible hom eff flag width none
  have mark : quadricMarkedEndpointOpen (geometric F) D S (baseSpace H) 6 none=O := by
    ext v
    exact ⟨And.left,fun off ↦ ⟨off,fun _ bad ↦ (by decide : (6:ℕ)≠4) bad |>.elim⟩⟩
  have plain : quadricEndpointOpen (geometric F) D (baseSpace H) 6=O := by
    ext v
    exact ⟨And.left,fun off ↦ ⟨off,fun _ bad ↦ (by decide : (6:ℕ)≠4) bad |>.elim⟩⟩
  have mask : {x | geomGrid O x}={x : Vec k 9 | x∉H} := by
    ext x
    exact not_congr (SetLike.ext_iff.mp (show planeFieldPoints k (baseSpace H)=H from planeFieldPoints_extension H) x)
  rw [mark] at adm
  obtain ⟨cx,V,m,len,vh,cut,stable⟩ := adm
  refine ⟨⟨cx.enlarge (le_max_left ..),V,m,len.trans (le_max_left ..),vh,cut,stable⟩,?_⟩
  intro ψ nt
  obtain ⟨_,_,all⟩ := singular k (by omega) hom eff flag width branch.2.choose_spec.choose_spec.1
    branch.2.choose_spec.choose_spec.2 branch.1 (Or.inl (by decide))
  have first := (all ψ nt).2
  rw [plain,mask] at first
  have second := regular k char size F hom H D S flag width branch ψ nt
  let gone (z : Vec k (9+9)) := geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z)
  let plus (h x : Vec k 9) (a r : k) := a*r*(a+r)≠0 ∧ x+(r/(a+r)) • h∉H
  have second' : fitsFifth (n:=9) (fun z ↦ if gone z then 0 else scalarPiece ψ F {x | x∉H} plus (front z) (back z)) C b := by
    apply second.of_norm_le
    intro z
    by_cases off : gone z <;> simp [off,plus]
  have combined := fitsFifth_add (by positivity : (0:ℝ)≤(A+2)) nn first second'
  rw [mask]
  apply (combined.enlarge (le_max_right ..)).of_norm_le
  intro z
  by_cases off : gone z
  · simp [gone] at off
    simp [off,gone]
  change _≤‖(if gone z then 0 else _) + (if gone z then 0 else _)‖
  simp only [show ¬geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) from off,off,ite_false]
  apply le_of_eq (congrArg norm _)
  simp only [plus,scalarPiece,phaseSum,←mul_add,←Finset.sum_add_distrib,Set.mem_ofPred_eq]
  apply congrArg _
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases on : x+(r/(a+r)) • front z∈H <;> simp [on]

end DimensionGrowth
