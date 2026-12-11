/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricPhysicalCutDimension
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricPhysicalCutTrace
import all DimensionGrowth.Proofs.QuadraticForms.Geometry.Radicals.QuadricRadicalPhysicalCut
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricPhysicalShiftSupport
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricPhysicalPairBound
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricRegularRadicalSystem

/-! For a free scalar family the degree-thirteen physical support pays
one shift condition and four independent frequency conditions. -/
public noncomputable section
open Module MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth
open MaskedRay QuadricRadicalCut

theorem quadricFreePair_highSupport :
    ∃ (D p₀ A : ℕ),∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)], p₀<ringChar k →
      ∀ (F : Poly k (7+3)),F.IsHomogeneous 3 → ∀ (M : Mat k 7),M.IsSymm →
      ∀ (B : Fin 7 → Poly k 3),(∀ i,(B i).IsHomogeneous 2) → ∀ (C : Vec k 3 → k),
      (∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B C x t) →
      ∀ (c : M.mulVecLin.ker), (∃ t : Vec k 3,eval t (quadricRadicalOutputMap M B c)≠0) →
      ∀ (ψ : AddChar k ℂ), ψ≠1 → ∃ S : Vec (Alg k) (10+10) → Set (Vec (Alg k) 2),
        complexity (joint S) D ∧ (∀ a,codimAtLeast {z | a∈S z} 5) ∧
        ∀ (z : Vec k (10+10)) (s : Vec k 2),
          c.val ⬝ᵥ (front (n:=3) (back (m:=10) z))=0 →
          eval (back (m:=7) (n:=3) (front (n:=10) z)) (quadricRadicalOutputMap M B c)=0 →
          ¬geomGrid (S (extendVec (algebraMap k (Alg k)) z)) s →
          ‖quadricPhysicalPair F ψ (front z) (back z) s‖≤A*residueSize k^(6:ℝ) := by
  obtain ⟨b,sized⟩ := QuadricRadicalCut.size
  obtain ⟨e,p,A,fourier⟩ := physicalHighSupport_of_fibreDimension 10 9 13 b (by decide) (by decide)
  obtain ⟨D,inter⟩ := shiftFibre_support e
  refine ⟨D,max p 2,A,?_⟩
  intro k _ _ _ char F hom M sym B bh C model c pos ψ nt
  let Q := quadricRadicalOutputMap M B c
  have qh := quadricRadicalOutput_homogeneous M B bh Q ⟨c,rfl⟩
  let P := rename (Fin.natAdd 7) (geometric Q)
  have dp : P.totalDegree≤2 := (totalDegree_rename_le ..).trans ((qh.map _).totalDegree_le)
  let η := algebraMap k (Alg k)
  have ev (h : Vec k 10) : eval (extendVec η h) P=η (eval (back (m:=7) (n:=3) h) Q) := by
    rw [show P=rename (Fin.natAdd 7) (geometric Q) from rfl,eval_rename]
    exact (map_eval η _ Q).symm
  obtain ⟨t,hit⟩ := pos
  have nz : P≠0 := by
    have own := (ev (Fin.append (0 : Vec k 7) t)).trans_ne ((map_ne_zero η).mpr (show eval (back (m:=7) (Fin.append (0 : Vec k 7) t)) Q≠0 from by
      rw [show back (m:=7) (Fin.append (0 : Vec k 7) t)=t from funext (Fin.append_right (0 : Vec k 7) t)];exact hit))
    exact fun eq ↦ own (eq ▸ map_zero _)
  obtain ⟨E,cx,slices,off⟩ := fourier k ((le_max_left ..).trans_lt char) 12 (family F Q) ψ nt
    (sized k F Q hom qh) (finiteOutputs F Q) (domainDimension F Q ⟨t,hit⟩)
  obtain ⟨cs,js⟩ := inter (Alg k) P dp nz E cx slices
  refine ⟨_,cs,js,?_⟩
  intro z s freq shift absent
  let h : Vec k 10 := front (n:=10) z
  let w : Vec k 10 := back (m:=10) (n:=10) z
  have miss : ¬geomGrid E (Fin.append (Fin.append s h) w) := fun hit ↦ absent
    ⟨(ev h).trans (show η (eval (back (m:=7) h) Q)=0 by rw [shift,map_zero]),
      (physicalScalarFibre_grid (n:=10) E z s).mpr hit⟩
  by_cases good : s 0*s 1*(s 0+s 1)≠0
  · have eq := QuadricRadicalCut.trace F M sym B bh C model ψ nt (by omega) (front (m:=7) (n:=3) h) (front (m:=7) (n:=3) w) (back (m:=7) (n:=3) h) (back (m:=7) (n:=3) w) s good c freq shift
    dsimp only at eq
    rw [show Fin.append (front (m:=7) (n:=3) h) (back (m:=7) (n:=3) h)=h from Fin.append_castAdd_natAdd,
      show Fin.append (front (m:=7) (n:=3) w) (back (m:=7) (n:=3) w)=w from Fin.append_castAdd_natAdd] at eq
    change ‖quadricPhysicalPair F ψ h w s‖≤_
    rw [←eq]
    simpa only [Nat.reduceSub,Nat.cast_ofNat,show (12:ℝ)/2=6 from by norm_num] using off _ miss
  · rw [quadricPhysicalPair,ite_eq_right good,norm_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

end DimensionGrowth
