/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Geometry.MovingRadicalGenericCentre
import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightGroundPencil
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilCommonRadicalOutput
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRayRankRows

/-! Nonzero centres of generic rank away from the low-rank budgets of
the count for pencils with moving radicals. Two active common outputs give a finite set of centres even
when their quadrics share a factor. -/
public noncomputable section
open Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
open MovingEightPair Pencil RegularRadical
variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] {N r : ℕ}

theorem genericRankRows (seven : 7≤N) (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2)
    {F : Poly k (N+2)} (hom : F.IsHomogeneous 3) (full : effective F=N+2) (P : Pencil k N)
    (model : ∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C)
    (mask keep : Vec k 2 → Prop) (rank : ∀ t,keep t → (P.matrix t).rank=r)
    (active : 0<finrank k P.commonRadical → ∀ t,keep t → ∃ a∈P.commonRadical,eval t (radicalOutput P a)≠0)
    (large : N+18≤3*r ∨ (0<finrank k P.commonRadical ∧ N+12≤3*r) ∨ (2≤finrank k P.commonRadical ∧ N+6≤3*r)) :
    fitsFifth (fun z : Vec k ((N+2)+(N+2)) ↦ if front z=0 then 0 else genericPart ψ F mask keep (front z) (back z))
      4 ((N+2)+(N+2)) := by
  let q := residueSize k
  let β := (N:ℝ)-r/2
  have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  have finish (i : ℕ) (budget : N+6+6*i≤3*r)
      (bound : ∀ σ : k,σ≠0 → ∀ v : Vec k N,((commonCentres P keep σ v).card:ℝ)≤4*q^i) := by
    apply wholeRow seven (fun z ↦ if front z=0 then (0:ℂ) else genericPart ψ F mask keep (front z) (back z)) (β+i) 4
    · have num : (N:ℝ)+6+6*i≤3*r := by exact_mod_cast budget
      dsimp [β];linarith
    · intro z
      split_ifs
      · exact norm_zero.trans_le (mul_nonneg (by norm_num) (Real.rpow_nonneg qp.le _))
      · have est := genericCentre_bound ψ nt odd hom P model mask keep rank (4*q^i) (by positivity) bound (front z) (back z)
        change _≤4*q^(β+(i:ℝ))
        rw [Real.rpow_add qp,Real.rpow_natCast]
        exact est.trans_eq (by ring)
  rcases large with hi | ⟨one,hi⟩ | ⟨two,hi⟩
  · apply finish 2 (by omega)
    intro σ _ v
    have raw := (commonCentres P keep σ v).card_le_univ
    have n : (commonCentres P keep σ v).card≤(Fintype.card k)^2 := by simpa using raw
    have nn : ((commonCentres P keep σ v).card:ℝ)≤q^2 := by change _≤(Fintype.card k:ℝ)^2;exact_mod_cast n
    linarith [sq_nonneg q]
  · apply finish 1 (by omega)
    intro σ nz v
    have bound := commonCentres_card_le P keep (active one) nz v
    have nn : ((commonCentres P keep σ v).card:ℝ)≤2*q := by change _≤2*(Fintype.card k:ℝ);exact_mod_cast bound
    rw [pow_one];linarith
  · apply finish 0 (by omega)
    let E := splitEndpointCoordinates k N 2
    have frame : P.hasModel F := ⟨E.toLinearMap,E.surjective,fun x ↦ by
      have h := model (E x).1 (E x).2
      change eval (E.symm (E x)) F=_ at h
      rwa [E.symm_apply_apply] at h⟩
    have independent := P.commonRadical_output_ne_zero_of_translations (fun v ↦ vertex_of_cubic_translations hom v) full frame
    intro σ nz v
    rw [pow_zero,mul_one]
    exact_mod_cast commonCentres_card_four P keep (active (by omega)) two independent nz v

end DimensionGrowth.MovingRadical
