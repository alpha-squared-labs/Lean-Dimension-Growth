/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SevenVariables.SevenPencilCentreRows
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SevenVariables.SevenPencilRegularWideEndpoints
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SevenVariables.SevenPencilRegularOffAxis
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SevenVariables.SevenPencilPositiveOffAxis
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SevenVariables.SevenPencilRegularCentreDivisor
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.SevenVariables.SevenPencilPositiveGenericPair
import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightGroundPencil

/-! Off the marked hyperplane, the seven-variable tangent pencil of
transverse rank five uses the original hyperplane at both endpoints. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.Pencil
open MovingEightPair MovingRadical RegularRadical
open ZeroCentre (regularMember)

theorem sevenPencil_highRankOffAxisRows (projection : Claim.projectScalarStrata) :
    ∃ (C : ℝ) (b p₀ : ℕ),0≤C ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],
      p₀<ringChar k → 7≤Fintype.card k → ∀ (P : Pencil k 7) (F : Poly k 9),F.IsHomogeneous 3 → effective F=9 →
      (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
      P.M₁.rank=2 → (∀ v,quad P.M₁ v=0 → P.M₁ *ᵥ v=0) → finrank k P.commonRadical≤1 →
      (∀ t : Vec k 2,t 0≠0 → 5≤(P.matrix t).rank) →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (n:=9) (fun z ↦ if front z=0 then 0 else
        genericPart ψ F (fun t ↦ t 0≠0) (fun t ↦ t 0≠0) (front z) (back z)) C b := by
  obtain ⟨K,p,kpos,pair⟩ := sevenRegular_wideEndpointPair
  let D₀ := max K 4
  obtain ⟨A,b₀,p₀,physical⟩ := sevenPencil_polynomialCentreRows projection D₀ (kpos.le.trans (le_max_left ..))
  obtain ⟨C,b,nC,regular⟩ := sevenRegular_offAxisTables 1 A b₀ (Nat.cast_nonneg A)
  obtain ⟨E,e,nE,positive⟩ := sevenPositive_offAxisTables 1 A b₀ (Nat.cast_nonneg A)
  refine ⟨max C E,max b e,max p p₀,nC.trans (le_max_left ..),?_⟩
  intro k _ _ _ _ char size P F hom full model two anis small ranks ψ nt
  let Y : Poly k 2 := X 0
  have hy : Y.IsHomogeneous 1 := isHomogeneous_X k _
  let M := MaskedRay.EndpointOpen.ofForm Y hy (by decide : 0<1)
  have mask : M.test=(fun t ↦ t 0≠0) := by
    funext t
    change (eval t (X 0)≠0)=(t 0≠0)
    rw [eval_X]
  have div : MaskedRay.rayDivisor M 1 := ⟨Y,hy,X_ne_zero _,fun _ hit ↦ hit⟩
  obtain ⟨s,_,_,width,_⟩ := pencil_anisotropicAxis_peak P size
    ⟨![1,0],by have h := ranks ![1,0] (by simp);omega⟩ anis
  have nonneg (a : ℝ) (upper : a≤D₀) : a*residueSize k^(5:ℝ)≤D₀*residueSize k^(5:ℝ) :=
    mul_le_mul_of_nonneg_right upper (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  by_cases free : finrank k P.commonRadical=0
  · have rk : (P.matrix s).rank=7 := by omega
    have reg : P.regular := ⟨s,((mulVec_surjective_iff_isUnit.mp (mulVec_surjective_iff_rank_eq_card.mpr
      (rk.trans (Fintype.card_fin _).symm))).map detMonoidHom).ne_zero⟩
    have off (t : Vec k 2) (hit : regularMember P t) : t 0≠0 := by
      have ht : (P.matrix t).rank=7 := by simpa using rank_of_det_ne_zero hit
      intro z
      rw [Pencil.matrix,z,zero_smul,zero_add] at ht
      by_cases hz : t 1=0
      · simp [hz] at ht
      · rw [rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hz),two] at ht
        contradiction
    let D := (pencilPolynomial P).det
    have keep : (fun t ↦ eval t D≠0)=regularMember P := by
      funext t
      exact propext (by rw [show eval t D=(P.matrix t).det from SixRegular.memberDeterminant_eval P t];rfl)
    have est := physical k ((le_max_right ..).trans_lt char) F hom 7 D (by decide) (by decide)
      (SixRegular.memberDeterminant_homogeneous P) (SixRegular.memberDeterminant_nonzero P reg) ψ nt (fun h w a ↦ by
        rw [keep]
        have result := pair k ((le_max_left ..).trans_lt char) ψ nt F P hom reg model (fun t ↦ t 0≠0) off h w a
        exact (show ‖_‖≤K*residueSize k^(5:ℝ) from by
          simpa only [show (5:ℝ)=(5:ℕ) by norm_num,Real.rpow_natCast] using result).trans (nonneg K (le_max_left ..)))
    have joined := regular k (by omega) P F hom full reg model off ranks M div ψ nt (by simpa only [mask,keep] using est)
    exact ((by simpa only [mask] using joined : fitsFifth _ C b).enlarge (le_max_left ..)).monoConstant (le_max_left ..)
  have dim : 6+finrank k P.commonRadical=7 := by omega
  have peak : (P.matrix s).rank=6 := by omega
  let split := splitEndpointCoordinates k 7 2
  have frame : P.hasModel F := ⟨split.toLinearMap,split.surjective,fun x ↦ by
    have h := model (split x).1 (split x).2
    change eval (split.symm (split x)) F=_ at h
    rwa [split.symm_apply_apply] at h⟩
  have ind := P.commonRadical_output_ne_zero_of_translations (fun v ↦ vertex_of_cubic_translations hom v) full frame
  obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp (show 1≤finrank k P.commonRadical by omega))
  obtain ⟨d,D,dp,db,form,nd,val⟩ := P.offAxis_regularCentreDivisor dim ⟨s,peak⟩ ⟨v,hv,ind v hv nv⟩
  have keep : (fun t ↦ eval t D≠0)=(fun t ↦ t 0≠0 ∧ regularDirection P t) :=
    funext fun t ↦ propext (val t)
  have est := physical k ((le_max_right ..).trans_lt char) F hom d D dp (by omega) form nd ψ nt (fun h w a ↦ by
    rw [keep]
    exact (sevenPositive_genericPair P dim (by omega) ind F hom model (fun t ↦ t 0≠0)
      (fun t ↦ t 0≠0 ∧ regularDirection P t) (fun _ ht ↦ ht.2) ψ nt h w a).trans (nonneg 4 (le_max_right ..)))
  have joined := positive k size P F hom full model two anis (by omega) ranks M div ψ nt (by simpa only [mask,keep] using est)
  exact ((by simpa only [mask] using joined : fitsFifth _ E e).enlarge (le_max_right ..)).monoConstant (le_max_right ..)

end DimensionGrowth.Pencil
