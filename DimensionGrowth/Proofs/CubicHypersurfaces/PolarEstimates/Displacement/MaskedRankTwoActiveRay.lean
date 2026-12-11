/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedRaySingleScale
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalRayGrid
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreStrata
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayFreeSupport

/-! A deleted rank-two normal direction with a nonzero radical twist.
The bounds use the prescribed endpoint mask and do not require a polynomial
divisor for its other excluded directions. -/
public noncomputable section
open Matrix Module MvPolynomial Submodule
open scoped Classical
namespace DimensionGrowth
open MaskedRay Pencil
open RegularRadical (deletedRayGrid_support)

theorem pencilRankTwo_activeRay (m : ℕ) (seven : 7≤m) : ∃ B : ℕ,
    ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],3≤Fintype.card k →
    ∀ (P : Pencil k m) (F : Poly k (m+2)),F.IsHomogeneous 3 → effective F=m+2 →
    (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
    ∀ (M : EndpointOpen k) (γ : Point k 2),γ∈deletedDirections M → (P.matrix γ.rep).rank=2 →
    radicalRestriction (P.matrix γ.rep) (fun i ↦ eval γ.rep (P.b i))≠0 →
    ∀ (ψ : AddChar k ℂ), ψ≠1 → fitsFifth (n:=m+2) (fun z ↦ deletedOneRay ψ F M γ (front z) (back z)) 2 B := by
  obtain ⟨a,first⟩ := rayFrequencySupport m 3 (by omega)
  obtain ⟨b,second⟩ := deletedRayGrid_support m
  refine ⟨((m+2)+(m+2))+max a b+3,?_⟩
  intro k _ _ _ _ card P F hom full model M γ deleted rank active ψ nt
  let W := rayFrequencySpace P γ.rep
  have wd : finrank k W=3 := (rayFrequencySpace_finrank P γ.rep).trans (by rw [ite_eq_right active,rank])
  obtain ⟨U,cu,du,single⟩ := first k F hom W wd
  have std (z : Vec k (m+2)) : eval z F=quad (P.matrix (back z)) (front z)+
      dot (fun i ↦ eval (back z) (P.b i)) (front z)+eval (back z) P.C :=
    (congrArg (fun x ↦ eval x F) (show Fin.append (front (n:=2) z) (back (m:=m) z)=z from Fin.append_castAdd_natAdd)).symm.trans (model _ _)
  obtain ⟨T,ct,dt,free⟩ := second k card F hom P full std γ.rep γ.rep_ne_zero W le_sup_left
    (mem_sup_right (mem_span_singleton_self _)) 0 false
  simp only [wd,Bool.false_eq_true,ite_false,add_zero] at dt
  let G (z : Vec k ((m+2)+(m+2))) := deletedOneRay ψ F M γ (front z) (back z)
  let Q := residueSize k
  have pos : 0<Q := Nat.cast_pos.mpr Fintype.card_pos
  have odd : ringChar k≠2 := fun e ↦ NeZero.ne (2:k) (@CharP.cast_eq_zero k _ 2 (ringChar.of_eq e))
  have amp : (m:ℝ)-(P.matrix γ.rep).rank/2=(m:ℝ)-1 := by rw [rank];norm_num
  have rows (z : Vec k ((m+2)+(m+2))) : (¬geomGrid U z → G z=0) ∧ ‖G z‖≤2*Q^((m:ℝ)-1) ∧
      (¬geomGrid T z → ‖G z‖≤2*Q^((m:ℝ)-2)) := by
    let h := front (m:=m+2) (n:=m+2) z
    let w := back (m:=m+2) (n:=m+2) z
    have hw : Fin.append h w=z := Fin.append_castAdd_natAdd
    have top := (deletedOneRay_countBounds M ψ nt odd F hom P model γ h w).2 active
    rw [amp] at top
    refine ⟨?_,top,?_⟩
    · intro no
      change deletedOneRay ψ F M γ h w=0
      rw [deletedOneRay_eq_fixed ψ F hom M γ h w]
      have dead (u : k) : fixedDeletedRay ψ F M γ.rep h w u=0 := by
        by_contra live
        exact no (hw ▸ single h w u (fixedDeletedRay_frequency M ψ nt odd F P model γ.rep h w u live))
      simp [dead]
    intro away
    by_cases gone : G z=0
    · rw [gone,norm_zero]; exact mul_nonneg (by norm_num) (Real.rpow_nonneg pos.le _)
    have apart : γ.rep 0*(back (m:=m) (n:=2) h) 1-γ.rep 1*(back (m:=m) (n:=2) h) 0≠0 :=
      fun par ↦ gone (deletedOneRay_parallel_zero ψ F M γ deleted h w par)
    have out : front (m:=m) (n:=2) (gradientAt F h)∉W := by
      intro member
      obtain ⟨u,alive⟩ : ∃ u : k,fixedDeletedRay ψ F M γ.rep h w u≠0 := by
        by_contra! none
        apply gone
        change deletedOneRay ψ F M γ h w=0
        rw [deletedOneRay_eq_fixed ψ F hom M γ h w]
        simp [none]
      have linear := fixedDeletedRay_frequency M ψ nt odd F P model γ.rep h w u alive
      have v : front (m:=m) (n:=2) w∈W := by simpa using W.sub_mem linear (W.smul_mem u member)
      exact away (hw ▸ free h w apart member ((mem_freeRayFrequencySpace W γ.rep 0 false w).mpr ⟨v,by simp⟩))
    have small := (deletedOneRay_singleBound M ψ nt odd F hom P model γ h w out).2 active
    rw [amp] at small
    change ‖G z‖≤2*Q^((m:ℝ)-1)/Q at small
    have step := Real.rpow_sub pos ((m:ℝ)-1) 1
    rw [Real.rpow_one] at step
    exact small.trans_eq (by rw [mul_div_assoc,←step,show (m:ℝ)-1-1=(m:ℝ)-2 by ring])
  have wide : (7:ℝ)≤m := by exact_mod_cast seven
  apply fitsFifth_twoSupports (n:=m+2) ((m:ℝ)-2,m-4) ((m:ℝ)-1,2*(m-3)) 2 (by norm_num) (by simp;omega) (by simp;omega)
    (by push_cast;linarith) (by simp [Nat.cast_sub (show 4≤m by omega)];linarith)
    (by simp [Nat.cast_sub (show 3≤m by omega)];linarith) U T G (cu.enlarge (le_max_left ..)) du (ct.enlarge (le_max_right ..)) dt
    (fun z ↦ (rows z).2.1) (fun z ↦ (rows z).2.2) (fun z ↦ (rows z).1)

end DimensionGrowth
