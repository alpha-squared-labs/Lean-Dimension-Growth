/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

import all DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalCutDimension
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalCutTrace
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalCutFamily
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFour.NineRankFourShiftFibre
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricPhysicalPairBound
public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricRegularRadicalSystem

/-! For a free scalar family the degree-eleven physical support pays
one shift condition and three independent frequency conditions. -/
public noncomputable section
open Module MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth
open MaskedRay RegularRadicalCut NineRankFour

theorem nineRankFour_free_highSupport :
    ∃ (D p₀ A : ℕ),∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)], p₀<ringChar k →
      ∀ (F : Poly k (6+3)),F.IsHomogeneous 3 → ∀ (M : Mat k 6),M.IsSymm →
      ∀ (B : Fin 6 → Poly k 3),(∀ i,(B i).IsHomogeneous 2) → ∀ (C : Vec k 3 → k),
      (∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B C x t) →
      ∀ (c : M.mulVecLin.ker), (∃ t : Vec k 3,eval t (quadricRadicalOutputMap M B c)≠0) →
      ∀ (ψ : AddChar k ℂ), ψ≠1 → ∃ S : Vec (Alg k) (9+9) → Set (Vec (Alg k) 2),
        complexity (joint S) D ∧ (∀ a,codimAtLeast {z | a∈S z} 4) ∧
        ∀ (z : Vec k (9+9)) (s : Vec k 2),
          c.val ⬝ᵥ (front (n:=3) (back (m:=9) z))=0 →
          eval (back (m:=6) (n:=3) (front (n:=9) z)) (quadricRadicalOutputMap M B c)=0 →
          ¬geomGrid (S (extendVec (algebraMap k (Alg k)) z)) s →
          ‖quadricPhysicalPair F ψ (front z) (back z) s‖≤A*residueSize k^(5:ℝ) := by
  obtain ⟨b,sized⟩ := RegularRadicalCut.size 6
  obtain ⟨e,p,A,fourier⟩ := physicalHighSupport_of_fibreDimension 9 8 11 b (by decide) (by decide)
  obtain ⟨D,inter⟩ := shiftFibre_support e
  refine ⟨D,max p 2,A,?_⟩
  intro k _ _ _ char F hom M sym B bh C model c pos ψ nt
  let Q := quadricRadicalOutputMap M B c
  have qh := quadricRadicalOutput_homogeneous M B bh Q ⟨c,rfl⟩
  let P := rename (Fin.natAdd 6) (geometric Q)
  have dp : P.totalDegree≤2 := (totalDegree_rename_le ..).trans ((qh.map _).totalDegree_le)
  let η := algebraMap k (Alg k)
  have ev (h : Vec k 9) : eval (extendVec η h) P=η (eval (back (m:=6) (n:=3) h) Q) := by
    rw [show P=rename (Fin.natAdd 6) (geometric Q) from rfl,eval_rename]
    exact (map_eval η _ Q).symm
  obtain ⟨t,hit⟩ := pos
  have nz : P≠0 := by
    have own := (ev (Fin.append (0 : Vec k 6) t)).trans_ne ((map_ne_zero η).mpr (show eval (back (m:=6) (Fin.append (0 : Vec k 6) t)) Q≠0 from by
      rw [show back (m:=6) (Fin.append (0 : Vec k 6) t)=t from funext (Fin.append_right (0 : Vec k 6) t)];exact hit))
    exact fun eq ↦ own (eq ▸ map_zero _)
  obtain ⟨E,cx,slices,off⟩ := fourier k ((le_max_left ..).trans_lt char) 11 (family F Q) ψ nt
    (sized k F Q hom qh) (finiteOutputs F Q) (domainDimension F Q ⟨t,hit⟩)
  obtain ⟨cs,js⟩ := inter (Alg k) P dp nz E cx slices
  refine ⟨_,cs,js,?_⟩
  intro z s freq shift absent
  let h : Vec k 9 := front (n:=9) z
  let w : Vec k 9 := back (m:=9) (n:=9) z
  have miss : ¬geomGrid E (Fin.append (Fin.append s h) w) := fun hit ↦ absent
    ⟨(ev h).trans (show η (eval (back (m:=6) h) Q)=0 by rw [shift,map_zero]),
      (physicalScalarFibre_grid (n:=9) E z s).mpr hit⟩
  by_cases good : s 0*s 1*(s 0+s 1)≠0
  · have eq := RegularRadicalCut.trace F M sym B bh C model ψ nt (by omega) (front (m:=6) (n:=3) h) (front (m:=6) (n:=3) w) (back (m:=6) (n:=3) h) (back (m:=6) (n:=3) w) s good c freq shift
    dsimp only at eq
    rw [show Fin.append (front (m:=6) (n:=3) h) (back (m:=6) (n:=3) h)=h from Fin.append_castAdd_natAdd,
      show Fin.append (front (m:=6) (n:=3) w) (back (m:=6) (n:=3) w)=w from Fin.append_castAdd_natAdd] at eq
    change ‖quadricPhysicalPair F ψ h w s‖≤_
    rw [←eq]
    simpa only [Nat.reduceSub,Nat.cast_ofNat,show (10:ℝ)/2=5 from by norm_num] using off _ miss
  · rw [quadricPhysicalPair,ite_eq_right good,norm_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

end DimensionGrowth
