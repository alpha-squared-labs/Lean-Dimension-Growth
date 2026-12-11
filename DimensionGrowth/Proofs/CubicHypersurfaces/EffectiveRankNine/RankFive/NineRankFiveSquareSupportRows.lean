/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularPhysicalPairs
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroCentreFullRow
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilScalarFibres

/-! A codimension-four exceptional frequency support pays for constant
normal planes in the nine-variable rank-five physical pair. -/
public noncomputable section
open MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth
open Pencil

theorem nineRankFive_squareSupport_rows (projection : Claim.projectScalarStrata) (d : ℕ)
    (K : ℝ) (nk : 0≤K) :
    ∃ (C : ℝ) (b p : ℕ),0≤C ∧ ∀ (k : Type) [Field k] [Fintype k],p<ringChar k →
      ∀ (F : Poly k 9),F.IsHomogeneous 3 → ∀ (ψ : AddChar k ℂ),ψ≠1 →
      ∀ (S : Vec (Alg k) (9+9) → Set (Vec (Alg k) 2)),complexity (joint S) d →
      (∀ s,codimAtLeast {z | s∈S z} 4) →
      (∀ z s,‖quadricPhysicalPair F ψ (front z) (back z) s‖≤K*residueSize k^(11/2:ℝ)) →
      (∀ z s,¬geomGrid (S (extendVec (algebraMap k (Alg k)) z)) s →
        ‖quadricPhysicalPair F ψ (front z) (back z) s‖≤K*residueSize k^(5:ℝ)) →
      fitsFifth (fun z ↦ scalarPlaneAverage (quadricPhysicalPair F ψ (front z) (back z))) C b := by
  obtain ⟨A,b,p,na,ordinary⟩ := nineRegular_selectedPhysicalRows projection K nk
  obtain ⟨D,e,nd,exceptional⟩ := scalarPlaneAverage_fitsFifth projection 9 d 4 (by decide)
    (9/2) (11/2) K nk (by norm_num) (by norm_num)
  refine ⟨A+D,b+e,p,add_nonneg na nd,?_⟩
  intro k _ _ high F hom ψ nt S cx cod upper off
  let T (z : Vec k (9+9)) := quadricPhysicalPair F ψ (front z) (back z)
  let P (z : Vec k (9+9)) (s : Vec k 2) := geomGrid (S (extendVec (algebraMap k (Alg k)) z)) s
  let U z s := if P z s then 0 else T z s
  let V z s := if P z s then T z s else 0
  let q := residueSize k
  have pos (t : ℝ) : 0≤K*q^t := mul_nonneg nk (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have first := ordinary k high F hom ψ nt U (fun z s ↦ by by_cases h : P z s <;> simp [U,T,h]) (fun z s ↦ by
    by_cases h : P z s
    · simpa only [U,ite_eq_left h,norm_zero] using pos 5
    · simpa only [U,ite_eq_right h] using off z s h)
  have bound (z s) : ‖V z s‖≤K*q^(11/2:ℝ) := by
    by_cases h : P z s
    · simpa only [V,ite_eq_left h] using upper z s
    · simpa only [V,ite_eq_right h,norm_zero] using pos (11/2)
  have second := exceptional k S V cx cod (fun z ↦ average_norm_le _ _
    ((sum_le_sum (fun s _ ↦ bound z s)).trans_eq (by simp [Vec,q,residueSize])))
    (fun z s ↦ by simpa only [show (9/2+1:ℝ)=11/2 by norm_num] using bound z s)
    (fun z s h ↦ by simpa only [V,ite_eq_right (show ¬P z s from h),norm_zero] using pos (9/2))
  apply (fitsFifth_add na nd first second).of_norm_le
  intro z
  apply le_of_eq (congrArg norm _)
  simp only [scalarPlaneAverage,←mul_add,←sum_add_distrib]
  apply congrArg (_*·)
  refine sum_congr rfl fun s _ ↦ ?_
  by_cases h : P z s <;> simp [U,V,T,h]

end DimensionGrowth
