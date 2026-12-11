/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilVariableRankCentre
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.IsotropicPencils.GroundRankTwoPencilDisplacements
import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightGroundPencil
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilCommonRadicalOutput
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayRankRows

/-! Outside the marked hyperplane, a rank-two member controls all
remaining member ranks. The common-radical outputs cut the plane of
centres to dimension two, one or zero according to their dimension. -/
public noncomputable section
open Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth
open Pencil MovingEightPair MovingRadical RegularRadical

theorem pencil_rankTwo_offHyperplane_wide {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
    {m R : ℕ} (seven : 7≤m) (P : Pencil k m) {F : Poly k (m+2)} (hom : F.IsHomogeneous 3)
    (full : effective F=m+2)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (two : P.M₁.rank≤2) (ranks : ∀ t : Vec k 2,t 0≠0 → R≤(P.matrix t).rank)
    (large : 12≤m ∨ m+18≤3*R) (mask : Vec k 2 → Prop) (ψ : AddChar k ℂ) (nt : ψ≠1) :
    fitsFifth (n:=m+2) (fun z ↦ genericPart ψ F mask (fun t ↦ t 0≠0) (front z) (back z))
      (4*((m+1:ℕ):ℝ)) ((m+2)+(m+2)) := by
  let keep (t : Vec k 2) := t 0≠0
  let Q := residueSize k
  have qp : 0<Q := Nat.cast_pos.mpr Fintype.card_pos
  have odd : ringChar k≠2 := fun eq ↦ NeZero.ne (2:k) (by simpa using (ringChar.spec k 2).2 (by rw [eq]))
  have finish (r i : ℕ) (rank : ∀ t,keep t → r≤(P.matrix t).rank) (budget : m+6+6*i≤3*r)
      (cap : ∀ σ : k,σ≠0 → ∀ v : Vec k m,((commonCentres P keep σ v).card:ℝ)≤4*Q^i) := by
    apply Pencil.wholeRow seven (fun z ↦ genericPart ψ F mask keep (front z) (back z)) ((m:ℝ)-r/2+i) (4*((m+1:ℕ):ℝ))
    · have num : (m:ℝ)+6+6*i≤3*r := by exact_mod_cast budget
      linarith
    · intro z
      have est := pencil_variableRankCentre_norm ψ nt odd hom P model mask keep rank (4*Q^i) (by positivity) cap (front z) (back z)
      change _≤4*((m+1:ℕ):ℝ)*Q^((m:ℝ)-r/2+(i:ℝ))
      rw [Real.rpow_add qp,Real.rpow_natCast]
      exact est.trans_eq (by ring)
  have allCap (σ : k) (_ : σ≠0) (v : Vec k m) : ((commonCentres P keep σ v).card:ℝ)≤4*Q^2 := by
    have n : (commonCentres P keep σ v).card≤(Fintype.card k)^2 := by simpa using (commonCentres P keep σ v).card_le_univ
    have nn : ((commonCentres P keep σ v).card:ℝ)≤Q^2 := by change _≤(Fintype.card k:ℝ)^2;exact_mod_cast n
    linarith [sq_nonneg Q]
  rcases large with wide | high
  swap
  · exact finish R 2 ranks (by omega) allCap
  let E := splitEndpointCoordinates k m 2
  have frame : P.hasModel F := ⟨E.toLinearMap,E.surjective,fun x ↦ by
    have h := model (E x).1 (E x).2
    change eval (E.symm (E x)) F=_ at h
    rwa [E.symm_apply_apply] at h⟩
  have independent := P.commonRadical_output_ne_zero_of_translations (fun v ↦ vertex_of_cubic_translations hom v) full frame
  let f := finrank k P.commonRadical
  have small : f≤3 := pencil_commonRadical_finrank_of_output P independent
  have rk (t : Vec k 2) (ht : keep t) : m-f-2≤(P.matrix t).rank := by
    have cost := pencil_independentMember_rankCost P t ht
    change m≤(P.matrix t).rank+P.M₁.rank+f at cost
    omega
  by_cases empty : f=0
  · exact finish (m-f-2) 2 rk (by omega) allCap
  by_cases middle : f≤2
  · apply finish (m-f-2) 1 rk (by omega)
    obtain ⟨a,ha,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Submodule.one_le_finrank_iff.mp (show 1≤f by omega))
    intro σ nz v
    have cut := pencil_commonCentres_card_of_output P a ha (independent a ha ne) keep nz v
    have nn : ((commonCentres P keep σ v).card:ℝ)≤2*Q := by change _≤2*(Fintype.card k:ℝ);exact_mod_cast cut
    rw [pow_one];linarith
  · apply finish (m-f-2) 0 rk (by omega)
    have live (t) (ht : keep t) : ∃ a∈P.commonRadical,eval t (radicalOutput P a)≠0 := by
      by_contra! all
      exact middle (pencil_commonRadical_dim_atSilent P hom full model t ht all)
    intro σ nz v
    rw [pow_zero,mul_one]
    exact_mod_cast commonCentres_card_four P keep live (show 2≤f by omega) independent nz v

end DimensionGrowth
