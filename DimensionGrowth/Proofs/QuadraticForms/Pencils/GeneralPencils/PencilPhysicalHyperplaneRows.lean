/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricPhysicalLinearRows
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalGenericPair
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryRankTwoScalarSum
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricSplitIntrinsicRows
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourierRows
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricHighRankOriginal

/-! Physical Fourier support and scalar projection for the original
penultimate coordinate and its two translated endpoint tests. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth
open Pencil MovingRadical

theorem pencil_physicalHyperplaneRows (projection : Claim.projectScalarStrata) (d j : ℕ) (pos : 0<j) (top : j≤2*(d+3))
    (β C : ℝ) (nn : 0≤C) (ord : 6*((j-1:ℕ)/2:ℝ)≤5*((d+3:ℕ):ℝ)-16)
    (exc : 6*β-(j-(d+3):ℕ)≤5*((d+3:ℕ):ℝ)-16) (jump : β≤((j-1:ℕ)/2:ℝ)+1) :
    ∃ (A : ℝ) (b p₀ : ℕ),0≤A ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ (F : Poly k (d+3)),F.IsHomogeneous 3 → ∀ (ψ : AddChar k ℂ),ψ≠1 →
      (∀ (h w : Vec k (d+3)) (s : Vec k 2),‖genericPairTerm (N:=d+1) ψ F (fun t ↦ t 0≠0) (fun t ↦ t 0≠0) h w s‖≤C*residueSize k^β) →
      fitsFifth (n:=d+3) (fun z ↦ genericPart (N:=d+1) ψ F (fun t ↦ t 0≠0) (fun t ↦ t 0≠0) (front z) (back z)) A b := by
  obtain ⟨A,b,p,an,rows⟩ := quadricPhysical_regularRows_of_bound projection d j pos top β C nn ord exc jump
  obtain ⟨b',lift⟩ := fitsFifth_scalarPiece_surjectivePullback (d+3) (d+3) b
  refine ⟨A,b',p,an,?_⟩
  intro k _ _ high F hom ψ nt raw
  let i := (0:Fin 3).natAdd d
  let j := (0:Fin 2).natAdd (d+1)
  let J := LinearEquiv.funCongrLeft k k (Equiv.swap j i)
  let G := linearPullback J.symm.toLinearMap F
  have head (x : Vec k (d+3)) : J x i=x j := by
    change x ((Equiv.swap j i) i)=_
    rw [Equiv.swap_apply_right]
  have value (x : Vec k (d+3)) : eval (J x) G=eval x F := by simp [G,eval_linearPullback]
  have coeff (h x : Vec k (d+3)) (a b : k) (den : a+b≠0) :
      (a*(J x i)+b*(J x+J h) i≠0 ↔ (x+(b/(a+b)) • h) j≠0) := by
    rw [←map_add,head,head]
    have fac : a*x j+b*(x+h) j=(a+b)*(x+(b/(a+b)) • h) j := by
      change a*x j+b*(x j+h j)=(a+b)*(x j+(b/(a+b))*h j)
      field_simp
      ring
    rw [fac,mul_ne_zero_iff,and_iff_right den]
  have fixed (h w : Vec k (d+3)) (s : Vec k 2) : ‖quadricPhysicalPair G ψ h w s‖≤C*residueSize k^β := by
    by_cases live : s 0*s 1*(s 0+s 1)≠0
    swap
    · rw [quadricPhysicalPair,ite_eq_right live,norm_zero]
      exact mul_nonneg nn (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    obtain ⟨h,rfl⟩ := J.surjective h
    obtain ⟨w,rfl⟩ := (rankTwoDualFrame J).surjective w
    let a := s 0
    let b := s 1
    have den : a+b≠0 := right_ne_zero_of_mul live
    have bound := raw h w s
    rw [genericPairTerm,ite_eq_left live] at bound
    rw [quadricPhysicalPair,ite_eq_left live]
    apply le_trans (le_of_eq (congrArg norm ?_)) bound
    unfold phaseSum
    conv_lhs => rw [←J.toEquiv.sum_comp]
    apply Finset.sum_congr rfl
    intro x _
    have same (z : Vec k (d+3)) : back (m:=d) (n:=3) (J z) 0=z j := head z
    have matchCentre : quadricCentreCoefficient (back (m:=d) (J x)) (back (m:=d) (J h)) a b≠0 ↔
        (x+(b/(a+b)) • h) j≠0 := coeff h x a b den
    dsimp only [a,b] at matchCentre
    simp only [LinearEquiv.coe_toEquiv,Set.mem_ofPred_eq,appendMask,←J.map_add,same,
      matchCentre,value,rankTwoDualFrame_pair,and_assoc]
    rfl
  let Q := {x : Vec k (d+3) | x i≠0}
  let keep (h x : Vec k (d+3)) (a b : k) := a*b*(a+b)≠0 ∧ a*x i+b*(x+h) i≠0
  have table := rows k high G (homogeneous_linearPullback _ hom) ψ nt fixed
  have lifted := lift k J.toLinearMap J.surjective ψ nt G Q ∅ keep A an (by simpa only [Set.mem_empty_iff_false,ite_false] using table)
  simp only [Set.mem_empty_iff_false,ite_false] at lifted
  have eq : F=linearPullback J.toLinearMap G := frame_inverse_pullback J F
  have q : {x : Vec k (d+3) | back (m:=d+1) (n:=2) x 0≠0}=J.toLinearMap ⁻¹' Q := by
    ext x
    change x j≠0 ↔ J x i≠0
    rw [head]
  have conditions : (fun h x (a b : k) ↦ a*b*(a+b)≠0 ∧ back (m:=d+1) (n:=2) (x+(b/(a+b)) • h) 0≠0)=
      (fun h x ↦ keep (J.toLinearMap h) (J.toLinearMap x)) := by
    funext h x a b
    exact propext (and_congr_right (fun hit ↦ (coeff h x a b (right_ne_zero_of_mul hit)).symm))
  unfold genericPart
  rwa [eq,q,conditions]

end DimensionGrowth
