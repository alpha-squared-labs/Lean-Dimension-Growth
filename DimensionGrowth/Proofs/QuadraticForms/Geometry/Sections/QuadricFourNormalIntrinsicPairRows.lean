/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFourNormalPhysicalRows
import all DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFourNormalPhysicalRows
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourierRows
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricSplitIntrinsicRows

/-! Transport a bound on the original fixed scalar pair, with its two
endpoint hyperplanes and its regular centre, to the canonical physical
family. The normal frame and all frequency twists stay in the ground field. -/
public noncomputable section
open Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.QuadricFourNormal

theorem intrinsic_pair_rows (projection : Claim.projectScalarStrata) (N j : ℕ) (pos : 0<j) (top : j≤2*(N+4))
    (β K₀ : ℝ) (nonneg : 0≤K₀) (ord : 6*((j-1:ℕ)/2:ℝ)≤5*((N+4:ℕ):ℝ)-16)
    (exc : 6*β-(j-(N+4):ℕ)≤5*((N+4:ℕ):ℝ)-16) (jump : β≤((j-1:ℕ)/2:ℝ)+1) :
    let n := N+4
    ∃ (A : ℝ) (b p : ℕ),0≤A ∧ ∀ (k : Type) [Field k] [Fintype k],p<ringChar k →
      ∀ (F : Poly k n) (L : Vec k n ≃ₗ[k] Vec k N × Vec k 4),F.IsHomogeneous 3 →
      ∀ ψ : AddChar k ℂ,ψ≠1 →
      (∀ (h w : Vec k n) (b r : k),b*r*(b+r)≠0 →
        ‖phaseSum ψ {x | appendMask {y | (L y).2 0≠0} h x ∧ coeff (L h).2 (L x).2 b r≠0}
          (fun x ↦ b*eval x F+r*eval (x+h) F+dot w x)‖≤K₀*residueSize k^β) →
      fitsFifth (fun z : Vec k (n+n) ↦
        scalarPiece ψ F {x | (L x).2 0≠0} (fun h x b r ↦ b*r*(b+r)≠0 ∧ b*(L x).2 0+r*(L (x+h)).2 0≠0)
        (front z) (back z)) A b := by
  intro n
  obtain ⟨K,b,p,nn,table⟩ := quadricPhysical_regularRows_of_bound projection (N+1) j pos top β K₀ nonneg ord exc jump
  obtain ⟨d,lift⟩ := fitsFifth_scalarPiece_surjectivePullback n n b
  refine ⟨K,d,p,nn,?_⟩
  intro k _ _ char F L hom ψ nt raw
  obtain ⟨J,head⟩ := standard_head L
  let i := (0:Fin 3).natAdd (N+1)
  let G := linearPullback J.symm.toLinearMap F
  have bound (h w : Vec k n) (s : Vec k 2) : ‖quadricPhysicalPair (N:=N+1) G ψ h w s‖≤K₀*residueSize k^β := by
    by_cases ok : s 0*s 1*(s 0+s 1)≠0
    swap
    · rw [quadricPhysicalPair,ite_eq_right ok,norm_zero]
      exact mul_nonneg nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    let h' := J.symm h
    let w' := quotientFourierFrequency J.toLinearMap w
    apply le_trans (le_of_eq ?_) (raw h' w' (s 0) (s 1) ok)
    apply congrArg norm
    rw [quadricPhysicalPair,ite_eq_left ok,phaseSum,phaseSum,←J.toEquiv.sum_comp]
    refine sum_congr rfl fun x _ ↦ ?_
    have shift : J x+h=J (x+h') := by rw [map_add,J.apply_symm_apply]
    have test : (J x i≠0 ∧ (J x+h) i≠0 ∧ s 0*J x i+s 1*(J x i+h i)≠0) ↔
        appendMask {y | (L y).2 0≠0} h' x ∧ coeff (L h').2 (L x).2 (s 0) (s 1)≠0 := by
      rw [shift,head,head,show h i=(L h').2 0 from J.apply_symm_apply h ▸ head h']
      exact and_assoc.symm
    have test' : ((back (m:=N+1) (J x):Vec k 3) 0≠0 ∧ (back (m:=N+1) (J x+h):Vec k 3) 0≠0 ∧
        quadricCentreCoefficient (back (J x)) (back h) (s 0) (s 1)≠0) ↔
        appendMask {y | (L y).2 0≠0} h' x ∧ coeff (L h').2 (L x).2 (s 0) (s 1)≠0 := test
    simp only [Set.mem_ofPred_eq,LinearEquiv.coe_toEquiv]
    by_cases yes : appendMask {y | (L y).2 0≠0} h' x ∧ coeff (L h').2 (L x).2 (s 0) (s 1)≠0
    · rw [ite_eq_left yes,ite_eq_left (test'.mpr yes)]
      change ψ (s 0*eval (J x) G+s 1*eval (J x+h) G+dot w (J x))=ψ (s 0*eval x F+s 1*eval (x+h') F+dot (quotientFourierFrequency J.toLinearMap w) x)
      rw [show G=_ from rfl,eval_linearPullback,eval_linearPullback,shift]
      change ψ (s 0*eval (J.symm (J x)) F+s 1*eval (J.symm (J (x+h'))) F+dot w (J x))=_
      rw [J.symm_apply_apply,J.symm_apply_apply,quotientFourierFrequency_dot]
      rfl
    · rw [ite_eq_right yes,ite_eq_right (mt test'.mp yes)]
  let S := {x : Vec k n | x i≠0}
  let keep (h x : Vec k n) (b r : k) := b*r*(b+r)≠0 ∧ b*x i+r*(x+h) i≠0
  have old := table k char G (homogeneous_linearPullback _ hom) ψ nt bound
  have ground := lift k J.toLinearMap J.surjective ψ nt G S ∅ keep K nn
    (by simpa only [Set.mem_empty_iff_false,ite_false] using old)
  simp only [Set.mem_empty_iff_false,ite_false] at ground
  have eq : F=linearPullback J.toLinearMap G := frame_inverse_pullback J F
  have mask : {x | (L x).2 0≠0}=J.toLinearMap ⁻¹' S := by ext x;change (L x).2 0≠0 ↔ J x i≠0;rw [head]
  have masks : (fun h x (b r : k) ↦ b*r*(b+r)≠0 ∧ b*(L x).2 0+r*(L (x+h)).2 0≠0)=
      (fun h x ↦ keep (J.toLinearMap h) (J.toLinearMap x)) := by
    funext h x b r;change _=(_ ∧ b*J x i+r*((J x+J h) i)≠0)
    rw [←map_add,head,head]
  rwa [eq,mask,masks]

end DimensionGrowth.QuadricFourNormal
