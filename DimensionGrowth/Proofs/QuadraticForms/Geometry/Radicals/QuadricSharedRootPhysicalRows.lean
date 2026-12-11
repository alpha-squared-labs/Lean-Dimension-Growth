/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Radicals.QuadricSharedRootZeroCentre
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilAnisotropicFixedPair
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilPhysicalHyperplaneRows
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFullRow
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricSplitIntrinsicRows
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourierRows
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricHighRankOriginal
import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightGroundPencil
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilCommonRadicalOutput

/-! Physical Fourier rows for the nonsplit shared-root transform on the
original field, with the prescribed endpoint open and section vertex. -/
public noncomputable section
open Matrix MvPolynomial Module
open scoped Classical
namespace DimensionGrowth
open MovingEightPair MovingRadical RegularRadical

theorem quadricSharedRoot_physicalOriginalRows (projection : Claim.projectScalarStrata) (d j : ℕ) (seven : 7≤d)
    (pos : 0<j) (top : j≤2*(d+3)) (β : ℝ) (ord : 6*((j-1:ℕ)/2:ℝ)≤5*((d+3:ℕ):ℝ)-16)
    (exc : 6*β-(j-(d+3):ℕ)≤5*((d+3:ℕ):ℝ)-16) (jump : β≤((j-1:ℕ)/2:ℝ)+1) :
    let m := d+1
    ∃ (A : ℝ) (B p₀ : ℕ),0≤A ∧ ∀ (k : Type) [Field k] [Fintype k] [IsGalois k (Alg k)] [NeZero (2:k)] [NeZero (3:k)] [NeZero (2:Alg k)],
    p₀<ringChar k → 3≤Fintype.card k → ∀ {F : Poly k (m+2)},F.IsHomogeneous 3 → effective F=m+2 →
    ∀ {H : Submodule k (Vec k (m+2))} {D E S T : Submodule (Alg k) (Vec (Alg k) (m+2))} {R : ℕ},
    normalFlag (geometric F) D S (baseSpace H) R → finrank (Alg k) S+3=m+2 →
    sharedRootTensorFlag (geometric F) E S T (baseSpace H) → (∀ v∈T,eval v (geometric F)=0) →
    (¬∃ U : Submodule k (Vec k (m+2)),baseSpace U=S) → (R≠4 ∨ m≠8) →
    (m:ℝ)/2+2≤β →
    (∀ f : ℕ,0<f → f≤3 → m≤R+2+f → (m:ℝ)-((max R (m-f-2):ℕ):ℝ)/2+(if f≤2 then 1 else 0)≤β) →
    ∀ (ψ : AddChar k ℂ),ψ≠1 →
    fitsFifth (n:=m+2) (fun z ↦ if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
      scalarPiece ψ F {x | geomGrid (quadricEndpointOpen (geometric F) D (baseSpace H) R) x}
        (fun _ _ b r ↦ b*r*(b+r)≠0) (front z) (back z)) A B := by
  intro m
  obtain ⟨a,b,axis⟩ := quadricSharedRoot_hyperplaneAndZero_original m (by dsimp [m];omega)
  obtain ⟨C,B,p,nn,table⟩ := pencil_physicalHyperplaneRows projection d j pos top β ((m+1:ℕ):ℝ) (Nat.cast_nonneg _) ord exc jump
  obtain ⟨b',lift⟩ := fitsFifth_scalarPiece_surjectivePullback (m+2) (m+2) B
  refine ⟨a+2+C,b+b',max p m,by positivity,?_⟩
  intro k _ _ _ _ _ _ char card F hom full H D E S T R flag width tensor zero nonsplit clean b₀ budget ψ nt
  obtain ⟨_,_,sing⟩ := axis k card hom full flag width tensor zero nonsplit (Or.inr (by dsimp [m];omega))
  have on := (sing ψ nt).2
  obtain ⟨_,V,L,N,J,P,desc,ran,frame,mask,model,iso,ker,two,_,ranks,_⟩ :=
    quadricSharedRoot_groundPencil_withFlagData hom flag width tensor zero nonsplit (m:=m) rfl
  have plain : quadricEndpointOpen (geometric F) D (baseSpace H) R={x | x∉baseSpace H} := by
    ext x
    refine ⟨And.left,fun off ↦ ⟨off,fun K rk dim ↦ ?_⟩⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,_,dims⟩ := flag
    rcases clean with no | no
    · exact (no rk).elim
    · exfalso
      apply no
      omega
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
  let Q := {y : Vec k (m+2) | back (m:=m) (n:=2) y 0≠0}
  let W := {x | geomGrid (quadricEndpointOpen (geometric F) D (baseSpace H) R) x}
  have maskEq : W=K.toLinearMap ⁻¹' Q := by
    ext x
    change geomGrid (quadricEndpointOpen (geometric F) D (baseSpace H) R) x ↔ back (m:=m) (n:=2) (K x) 0≠0
    rw [plain]
    apply Iff.trans _ (htest x).not
    exact not_congr (SetLike.ext_iff.mp (show planeFieldPoints k (baseSpace H)=H from planeFieldPoints_extension H) x)
  let off (h x : Vec k (m+2)) (b r : k) := b*r*(b+r)≠0 ∧ back (m:=m) (n:=2) (x+(r/(b+r)) • h) 0≠0
  let outside (h x : Vec k (m+2)) (b r : k) := b*r*(b+r)≠0 ∧ x+(r/(b+r)) • h∉H
  have offEq : outside=(fun h x ↦ off (K.toLinearMap h) (K.toLinearMap x)) := by
    funext h x b r
    simp only [outside,htest,off,map_add,map_smul,LinearEquiv.coe_toLinearMap]
  have cub := homogeneous_linearPullback K.symm.toLinearMap hom
  have size : m≤Fintype.card k := ((le_max_right p m).trans_lt char).le.trans
    (Nat.le_of_dvd Fintype.card_pos ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
  have anis (v : Vec k m) (z : quad P.M₁ v=0) : P.M₁ *ᵥ v=0 := by
    change v∈P.M₁.mulVecLin.ker
    rw [ker];exact (iso v).mp z
  have ind : ∀ a∈P.commonRadical,a≠0 → radicalOutput P a≠0 := by
    let E₀ := splitEndpointCoordinates k m 2
    have std' : P.hasModel G := ⟨E₀.toLinearMap,E₀.surjective,fun x ↦ by
      have h := std (E₀ x).1 (E₀ x).2
      change eval (E₀.symm (E₀ x)) G=_ at h
      rwa [E₀.symm_apply_apply] at h⟩
    exact P.commonRadical_output_ne_zero_of_translations (fun v ↦ vertex_of_cubic_translations cub v) eff std'
  let f := finrank k P.commonRadical
  have cap : f≤3 := pencil_commonRadical_finrank_of_output P ind
  have big : ∃ t,P.M₁.rank<(P.matrix t).rank := by
    refine ⟨![1,0],?_⟩
    have cost := pencil_independentMember_rankCost P ![1,0] (by simp)
    change m≤(P.matrix ![1,0]).rank+P.M₁.rank+f at cost
    have wide : 8≤ m := by dsimp [m];omega
    omega
  obtain ⟨s₀,off₀,_,peak,_⟩ := pencil_anisotropicAxis_peak P size big anis
  have lim : m≤R+2+f := peak ▸ Nat.add_le_add_right (ranks s₀ off₀).2 f
  have rows := table k ((le_max_left ..).trans_lt char) G cub ψ nt (fun h w s ↦ by
    by_cases z : f=0
    · have old := pencil_fixedPair_anisotropicNoRadical (by dsimp [m];omega : 5≤ m) size P cub std two.le anis z
        (fun t ↦ t 0≠0) ψ nt h w s
      have q : 1≤residueSize k := by change (1:ℝ)≤(Fintype.card k:ℝ);exact_mod_cast Fintype.card_pos (α:=k)
      exact old.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le q b₀) (Nat.cast_nonneg _))
    · have old := pencil_rankTwo_pair_of_budget P cub eff std two.le (fun t ht ↦ (ranks t ht).1) β (fun i eq _ ↦ by
        change i=f at eq;subst i
        simpa only [z,ite_false] using budget f (Nat.pos_of_ne_zero z) cap lim) (fun t ↦ t 0≠0) ψ nt h w s
      exact old.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show 4≤ m+1 by dsimp [m];omega))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
  have lifted := lift k K.toLinearMap K.surjective ψ nt G Q ∅ off C nn (by simpa only [genericPart,Q,off,Set.mem_empty_iff_false,ite_false] using rows)
  let gone (z : Vec k ((m+2)+(m+2))) := geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z)
  have second : fitsFifth (n:=m+2) (fun z ↦ if gone z then 0 else scalarPiece ψ F W outside (front z) (back z)) C b' := by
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


end DimensionGrowth
