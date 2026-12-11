/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalRayPartition
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedRayPartition
public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalGenericCentre
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightSingularRays

/-! Split the actual off-axis centres into regular directions and the
remaining rational rays, with both original endpoints on every piece. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth
open MovingEightPair MovingRadical RegularRadical
variable {k : Type} [Field k] [Fintype k] {m : ℕ}

@[expose] def pencilOffAxisRays (P : Pencil k m) := (RegularRadical.deletedDirections P).filter (fun γ ↦ γ.rep 0≠0)

private theorem offAxis_indicator (P : Pencil k m) (t : Vec k 2) (v : ℂ) :
    (if t 0≠0 ∧ ¬regularDirection P t then v else 0)=∑ γ∈pencilOffAxisRays P,if onRay γ t then v else 0 := by
  by_cases nt : t=0
  · simp [nt,onRay]
  let q := Projectivization.mk k t nt
  have test : q∈pencilOffAxisRays P ↔ t 0≠0 ∧ ¬regularDirection P t := by
    obtain ⟨a,rep⟩ := Projectivization.exists_smul_eq_mk_rep k t nt
    change (a:k) • t=q.rep at rep
    rw [pencilOffAxisRays,mem_filter,RegularRadical.mem_deletedDirections,←rep,regularDirection_smul P t a.ne_zero]
    simp [Pi.smul_apply,smul_eq_mul,a.ne_zero,and_comm]
  simp only [onRay_iff nt,sum_ite_eq']
  by_cases hit : q∈pencilOffAxisRays P
  · rw [ite_eq_left (test.mp hit),ite_eq_left hit]
  · rw [ite_eq_right (mt test.mpr hit),ite_eq_right hit]

theorem pencil_offAxis_partition (P : Pencil k m) (ψ : AddChar k ℂ) (F : Poly k (m+2)) (M : MaskedRay.EndpointOpen k) (h w : Vec k (m+2)) :
    genericPart ψ F M.test (fun t ↦ t 0≠0) h w=
      genericPart ψ F M.test (fun t ↦ t 0≠0 ∧ regularDirection P t) h w+
        ∑ γ∈pencilOffAxisRays P,MaskedRay.deletedOneRay ψ F M γ h w := by
  unfold genericPart MaskedRay.deletedOneRay scalarPiece phaseSum
  rw [←mul_sum,←mul_add]
  apply congrArg (_*·)
  rw [sum_comm (s:=pencilOffAxisRays P),←sum_add_distrib]
  apply sum_congr rfl;intro a _
  rw [sum_comm (s:=pencilOffAxisRays P),←sum_add_distrib]
  apply sum_congr rfl;intro b _
  rw [sum_comm (s:=pencilOffAxisRays P),←sum_add_distrib]
  apply sum_congr rfl;intro x _
  simp only [Set.mem_ofPred_eq,MaskedRay.EndpointOpen.mask,appendMask]
  by_cases keep : M.test (back (m:=m) (n:=2) x) ∧ M.test (back (m:=m) (n:=2) (x+h))
  · by_cases live : a*b*(a+b)≠0
    · simp only [and_iff_right keep,and_iff_right live]
      rw [←offAxis_indicator]
      by_cases off : back (m:=m) (n:=2) (x+(b/(a+b)) • h) 0≠0 <;>
        by_cases good : regularDirection P (back (m:=m) (n:=2) (x+(b/(a+b)) • h)) <;> simp [off,good]
    · simp only [live,false_and,and_false,ite_false,sum_const_zero,add_zero]
  · simp only [keep,false_and,ite_false,sum_const_zero,add_zero]

end DimensionGrowth
