/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalPhysicalFourier
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalPhysicalTwists
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.RegularRadicals.RegularRadicalRankSixPair
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.ZeroCentre.QuadricZeroFiniteTables
import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarProjection

/-! The regular rank-six centres of the count for pencils regular modulo the common radical in
width seven. Fourier in the nine original physical coordinates yields the two required rows after
projection in the two original endpoint scalars. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
open DimensionGrowth.Pencil
namespace DimensionGrowth.RegularRadical

private theorem physicalScalarFibre_grid {k : Type} [Field k] (E : Set (Vec (Alg k) ((2+9)+9)))
    (z : Vec k (9+9)) (s : Vec k 2) :
    geomGrid (physicalScalarFibre E (extendVec (algebraMap k (Alg k)) z)) s ↔
      geomGrid E (Fin.append (Fin.append s (front z)) (back z)) := by
  let η := algebraMap k (Alg k)
  have pack {p n} (u : Vec k p) (v : Vec k n) :
      extendVec η (Fin.append u v)=Fin.append (extendVec η u) (extendVec η v) := by
    funext i
    cases i using Fin.addCases <;> simp [extendVec,-Fin.natAdd_eq_addNat]
  change _ ↔ extendVec η (Fin.append _ _)∈E
  simp only [pack]
  rfl

/-- Uniform amplitude, complexity and characteristic threshold for the
(9/2,0) and (5,1) rows of the actual normalized regular transform. -/
theorem rankSixRegular_fitsFifth : ∃ b C p : ℕ,∀ (k : Type) [Field k] [Fintype k]
    [NeZero (2:k)] [NeZero (3:k)],p<ringChar k → ringChar k≠2 →
    ∀ (P : Pencil k 7) (F : Poly k 9), F.IsHomogeneous 3 → effective F=9 →
    6+finrank k P.commonRadical=7 →
    (∀ x t,eval (Fin.append x t) F=quad (P.matrix t) x+dot (fun i ↦ eval t (P.b i)) x+eval t P.C) →
    (∃ t : Vec k 2,(P.matrix t).rank=6) → ∀ ψ : AddChar k ℂ,ψ≠1 →
    fitsFifth (fun z : Vec k (9+9) ↦ if front z=0 then 0 else regularPart ψ F P (front z) (back z)) C b := by
  obtain ⟨d,sized⟩ := physicalTwists_size 11
  obtain ⟨B,p,T,fourier⟩ := nineFrequencySupport d
  let A := max 2 (T:ℝ)
  have nn : 0≤A := (by norm_num : (0:ℝ)≤2).trans (le_max_left ..)
  obtain ⟨R,b,_,project⟩ := scalarPlaneAverage_fitsFifth projectScalarStrata 9 (20+B) 1 (by decide)
    (9/2) 5 A nn (by norm_num) (by norm_num)
  obtain ⟨C,hC⟩ := exists_nat_ge R
  refine ⟨b,C,p,?_⟩
  intro k _ _ _ _ large odd P F hom full width model peak ψ nt
  obtain ⟨H,O,adm,grid⟩ := rankSix_open hom full P model width peak
  let X := physicalTwists F O
  obtain ⟨E,cx,fibres,off⟩ := fourier k large 11 X ψ nt (sized k F H O hom adm) (physicalTwists_finiteFibres F O)
  obtain ⟨joint,slices⟩ := physicalScalarFibre_support E cx fibres
  let pair (z : Vec k (9+9)) (s : Vec k 2) :=
    if front (n:=9) z=0 then 0 else rankSixPair ψ F P (front z) (back z) s
  have value (z : Vec k (9+9)) : scalarPlaneAverage (pair z)=
      if front (n:=9) z=0 then 0 else regularPart ψ F P (front z) (back z) := by
    by_cases zero : front (n:=9) z=0
    · simp [pair,zero,scalarPlaneAverage]
    · simpa only [pair,zero,ite_false] using (rankSixPair_average ψ F P (front z) (back z)).symm
  have qo : 1≤residueSize k := by
    change (1:ℝ)≤(Fintype.card k:ℝ)
    exact_mod_cast (show 1≤Fintype.card k from Fintype.card_pos)
  have qp := zero_le_one.trans qo
  have up {c : ℝ} (e : ℝ) (le : c≤A) := mul_le_mul_of_nonneg_right le (Real.rpow_nonneg qp e)
  have zero (e : ℝ) : ‖(0:ℂ)‖≤A*residueSize k^e := norm_zero.trans_le (mul_nonneg nn (Real.rpow_nonneg qp _))
  have bound := project k (physicalScalarFibre E) pair joint slices (fun z ↦ by
    rw [value]
    split_ifs
    · exact zero 5
    · have bd := (regularPart_bounds ψ nt odd hom full P model width (front z) (back z)).1
      norm_num only [Nat.cast_ofNat,show (7:ℝ)-6/2+1=5 by norm_num] at bd
      exact bd.trans (up 5 (le_max_left ..))) (fun z s ↦ by
    dsimp only [pair]
    split_ifs
    · exact zero _
    · exact (rankSixPair_bound ψ nt odd hom P model width _ _ s).trans
        ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le qo (by norm_num : (5:ℝ)≤9/2+1))
          (by norm_num : 0≤(2:ℝ))).trans (up _ (le_max_left ..)))) (fun z s absent ↦ by
    dsimp only [pair]
    split_ifs
    · exact zero _
    unfold rankSixPair
    split_ifs with live
    · rw [←physicalTwists_trace F P adm grid ψ s (front z) (back z) (mul_ne_zero_iff.mp live).2]
      exact (off _ (fun hit ↦ absent ((physicalScalarFibre_grid E z s).mpr hit))).trans (up _ (le_max_right ..))
    · exact zero _)
  apply fitsFifth.monoConstant _ hC
  simpa only [value] using bound

end DimensionGrowth.RegularRadical
