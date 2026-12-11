/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Radicals.QuadricSharedRootZeroCentre
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRankTwoWideCentres
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFullRow
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricSplitIntrinsicRows
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourierRows
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricHighRankOriginal

/-! The full nonsplit shared-root transform in the wide range, on the
original field, with the prescribed endpoint open and section vertex. -/
public noncomputable section
open MvPolynomial Module
open scoped Classical
namespace DimensionGrowth
open MovingRadical RegularRadical

theorem quadricSharedRoot_wideOriginalRows (m : ℕ) (seven : 7≤m) : ∃ A B : ℕ,
    ∀ (k : Type) [Field k] [Fintype k] [IsGalois k (Alg k)] [NeZero (2:k)] [NeZero (3:k)] [NeZero (2:Alg k)],
    3≤Fintype.card k → ∀ {F : Poly k (m+2)},F.IsHomogeneous 3 → effective F=m+2 →
    ∀ {H : Submodule k (Vec k (m+2))} {D E S T : Submodule (Alg k) (Vec (Alg k) (m+2))} {R : ℕ},
    normalFlag (geometric F) D S (baseSpace H) R → finrank (Alg k) S+3=m+2 →
    sharedRootTensorFlag (geometric F) E S T (baseSpace H) → (∀ v∈T,eval v (geometric F)=0) →
    (¬∃ U : Submodule k (Vec k (m+2)),baseSpace U=S) → (12≤m ∨ m+18≤3*R) →
    ∀ (ψ : AddChar k ℂ),ψ≠1 →
    fitsFifth (n:=m+2) (fun z ↦ if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
      scalarPiece ψ F {x | geomGrid (quadricEndpointOpen (geometric F) D (baseSpace H) R) x}
        (fun _ _ b r ↦ b*r*(b+r)≠0) (front z) (back z)) A B := by
  obtain ⟨a,b,axis⟩ := quadricSharedRoot_hyperplaneAndZero_original m seven
  obtain ⟨d,lift⟩ := fitsFifth_scalarPiece_surjectivePullback (m+2) (m+2) ((m+2)+(m+2))
  refine ⟨a+2+4*(m+1),b+d,?_⟩
  intro k _ _ _ _ _ _ card F hom full H D E S T R flag width tensor zero nonsplit large ψ nt
  obtain ⟨_,_,sing⟩ := axis k card hom full flag width tensor zero nonsplit (by omega)
  have on := (sing ψ nt).2
  obtain ⟨_,V,L,N,J,P,desc,ran,frame,mask,model,_,_,two,_,ranks,_⟩ :=
    quadricSharedRoot_groundPencil_withFlagData hom flag width tensor zero nonsplit (m:=m) rfl
  obtain ⟨O,opens,_,_⟩ := quadricSharedRoot_endpointNormalMask hom full flag width tensor zero nonsplit desc
    L N J ran frame mask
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
  have normal (x : Vec k (m+2)) : back (m:=m) (n:=2) (K x)=(J.symm x).2 := funext fun i ↦ Fin.append_right _ _ i
  have htest (x : Vec k (m+2)) : x∈H ↔ back (m:=m) (n:=2) (K x) 0=0 := by
    rw [normal]
    simpa only [Prod.mk.eta,LinearEquiv.apply_symm_apply] using mask (J.symm x).1 (J.symm x).2
  let Q := {y : Vec k (m+2) | back (m:=m) (n:=2) y∈O}
  let W := {x | geomGrid (quadricEndpointOpen (geometric F) D (baseSpace H) R) x}
  have maskEq : W=K.toLinearMap ⁻¹' Q := by
    ext x
    change geomGrid (quadricEndpointOpen (geometric F) D (baseSpace H) R) x ↔ back (m:=m) (n:=2) (K x)∈O
    rw [normal,←opens (J.symm x).1 (J.symm x).2,Prod.mk.eta,LinearEquiv.apply_symm_apply]
  let off (h x : Vec k (m+2)) (b r : k) := b*r*(b+r)≠0 ∧ back (m:=m) (n:=2) (x+(r/(b+r)) • h) 0≠0
  let outside (h x : Vec k (m+2)) (b r : k) := b*r*(b+r)≠0 ∧ x+(r/(b+r)) • h∉H
  have offEq : outside=(fun h x ↦ off (K.toLinearMap h) (K.toLinearMap x)) := by
    funext h x b r
    simp only [outside,htest,off,map_add,map_smul,LinearEquiv.coe_toLinearMap]
  have rows := pencil_rankTwo_offHyperplane_wide seven P (homogeneous_linearPullback _ hom) eff std two.le
    (fun t ht ↦ (ranks t ht).1) large (·∈O) ψ nt
  let C := 4*((m+1:ℕ):ℝ)
  have nn : 0≤C := by dsimp [C];positivity
  have lifted := lift k K.toLinearMap K.surjective ψ nt G Q ∅ off C nn (by simpa only [genericPart,Q,off,C,G,Set.mem_empty_iff_false,ite_false] using rows)
  let gone (z : Vec k ((m+2)+(m+2))) := geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z)
  have second : fitsFifth (n:=m+2) (fun z ↦ if gone z then 0 else scalarPiece ψ F W outside (front z) (back z)) C d := by
    apply lifted.of_norm_le
    intro z
    by_cases hidden : gone z
    · simp [hidden]
    · simp only [hidden,ite_false,Set.mem_empty_iff_false,←eq,←maskEq,←offEq]
      exact le_rfl
  have combined := fitsFifth_add (by positivity : (0:ℝ)≤(a+2)) nn on second
  convert combined using 1
  · funext z
    by_cases hidden : gone z
    · simp [show geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) from hidden,gone]
    simp only [show ¬geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) from hidden,hidden,ite_false]
    simp only [outside,W,scalarPiece,phaseSum,←mul_add,←Finset.sum_add_distrib,Set.mem_ofPred_eq]
    apply congrArg _
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hit : x+(r/(a+r)) • front z∈H <;> simp [hit]
  · dsimp [C];push_cast;ring

end DimensionGrowth
