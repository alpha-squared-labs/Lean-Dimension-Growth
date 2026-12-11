/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SevenVariables.SevenPencilHyperplaneRegular
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricPhysicalLinearRows
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryRankTwoScalarSum
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricSplitIntrinsicRows
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourierRows
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricHighRankOriginal

/-! The physical Fourier table for the marked seven-variable pencil.
The regular test retains both endpoints and the translated centre in
the complement of the original hyperplane. -/

public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth
open Pencil
set_option maxHeartbeats 500000

theorem sevenPencil_hyperplaneRows (projection : Claim.projectScalarStrata) :
    ∃ (C : ℝ) (b p₀ : ℕ),0≤C ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ (F : Poly k 9) (P : Pencil k 7), F.IsHomogeneous 3 → P.regular →
      (∀ t,Pencil.ZeroCentre.regularMember P t → t 0≠0) →
      (∀ t : Vec k 2,t 0≠0 → 6≤(P.matrix t).rank) →
      (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (n:=9) (fun z ↦ scalarPiece ψ F
        {x : Vec k 9 | back (m:=7) (n:=2) x 0≠0}
        (fun h x a b ↦ a*b*(a+b)≠0 ∧ back (m:=7) (n:=2) (x+(b/(a+b)) • h) 0≠0) (front z) (back z)) C b := by
  obtain ⟨C,p,np,raw⟩ := sevenHyperplane_regularFixedPair
  obtain ⟨A,b,p₁,nn,rows⟩ := quadricPhysical_regularRows_of_bound projection 6 10 (by decide) (by decide) 5 C
    np.le (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨d,lift⟩ := fitsFifth_scalarPiece_surjectivePullback 9 9 b
  refine ⟨A,d,max p p₁,nn,?_⟩
  intro k _ _ high F P hom reg axis six model ψ nt
  let i := (0:Fin 3).natAdd 6
  let j := (0:Fin 2).natAdd 7
  let J := LinearEquiv.funCongrLeft k k (Equiv.swap j i)
  let G := linearPullback J.symm.toLinearMap F
  have head (x : Vec k 9) : J x i=x j := by
    change x ((Equiv.swap j i) i)=_
    rw [Equiv.swap_apply_right]
  have value (x : Vec k 9) : eval (J x) G=eval x F := by simp [G,eval_linearPullback]
  have coeff (h x : Vec k 9) (a b : k) (den : a+b≠0) :
      (a*(J x i)+b*(J x+J h) i≠0 ↔ (x+(b/(a+b)) • h) j≠0) := by
    rw [←map_add,head,head]
    have fac : a*x j+b*(x+h) j=(a+b)*(x+(b/(a+b)) • h) j := by
      change a*x j+b*(x j+h j)=(a+b)*(x j+(b/(a+b))*h j)
      field_simp
      ring
    rw [fac,mul_ne_zero_iff,and_iff_right den]
  have fixed (h w : Vec k 9) (s : Vec k 2) : ‖quadricPhysicalPair G ψ h w s‖≤C*residueSize k^(5:ℝ) := by
    by_cases live : s 0*s 1*(s 0+s 1)≠0
    swap
    · rw [quadricPhysicalPair,ite_eq_right live,norm_zero]
      exact mul_nonneg np.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    obtain ⟨h,rfl⟩ := J.surjective h
    obtain ⟨w,rfl⟩ := (rankTwoDualFrame J).surjective w
    let a := s 0
    let b := s 1
    have den : a+b≠0 := right_ne_zero_of_mul live
    have bound := raw k ((le_max_left ..).trans_lt high) ψ nt F P hom reg axis six model h w a b den
    rw [quadricPhysicalPair,ite_eq_left live,show (5:ℝ)=(5:ℕ) from rfl,Real.rpow_natCast]
    apply le_trans (le_of_eq (congrArg norm ?_)) bound
    unfold phaseSum
    conv_lhs => rw [←J.toEquiv.sum_comp]
    apply Finset.sum_congr rfl
    intro x _
    have same (z : Vec k 9) : back (m:=6) (n:=3) (J z) 0=z j := head z
    have matchCentre : quadricCentreCoefficient (back (m:=6) (J x)) (back (m:=6) (J h)) a b≠0 ↔
        (x+(b/(a+b)) • h) j≠0 := coeff h x a b den
    dsimp only [a,b] at matchCentre
    simp only [LinearEquiv.coe_toEquiv,Set.mem_ofPred_eq,appendMask,←J.map_add,same,
      matchCentre,value,rankTwoDualFrame_pair,and_assoc]
    rfl
  let Q := {x : Vec k 9 | x i≠0}
  let keep (h x : Vec k 9) (a b : k) := a*b*(a+b)≠0 ∧ a*x i+b*(x+h) i≠0
  have table := rows k ((le_max_right ..).trans_lt high) G (homogeneous_linearPullback _ hom) ψ nt fixed
  have lifted := lift k J.toLinearMap J.surjective ψ nt G Q ∅ keep A nn (by simpa only [Set.mem_empty_iff_false,ite_false] using table)
  simp only [Set.mem_empty_iff_false,ite_false] at lifted
  have eq : F=linearPullback J.toLinearMap G := frame_inverse_pullback J F
  have q : {x : Vec k 9 | back (m:=7) (n:=2) x 0≠0}=J.toLinearMap ⁻¹' Q := by
    ext x
    change x j≠0 ↔ J x i≠0
    rw [head]
  have conditions : (fun h x (a b : k) ↦ a*b*(a+b)≠0 ∧ back (m:=7) (n:=2) (x+(b/(a+b)) • h) 0≠0)=
      (fun h x ↦ keep (J.toLinearMap h) (J.toLinearMap x)) := by
    funext h x a b
    exact propext (and_congr_right (fun hit ↦ (coeff h x a b (right_ne_zero_of_mul hit)).symm))
  rwa [eq,q,conditions]

end DimensionGrowth
