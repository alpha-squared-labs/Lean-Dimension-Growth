/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeUncontractedLevels
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Radicals.QuadricRadicalFreeQuadric
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFiveRadicalRows
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularProjectedRowSum

/-! The finite-scalar zero fibre and the full-scalar base rays of an
uncontracted rank-three net satisfy the fifth-scale budget separately. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem nineRankThree_uncontracted_regularRows {k : Type} [Field k] [Fintype k] [NeZero (2:k)]
    (F : Poly k 9) (M : Mat k 6) (sym : M.IsSymm) (rank : M.rank=3) (B : Fin 6 → Poly k 3)
    (bh : ∀ i,(B i).IsHomogeneous 2) (ess : quadricZeroCentreTangentEssential M B)
    (unc : noContractedRadicalLine (quadricRadicalOutputMap M B).range) (C : Vec k 3 → k)
    (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B C x t)
    (O : Set (Vec k 3)) (ψ : AddChar k ℂ) (nt : ψ≠1) (odd : ringChar k≠2) :
    fitsFifth (fun z : Vec k (9+9) ↦ quadricRegularCentreScalarPiece F O ψ
      (front (n:=3) (front (n:=9) z)) (front (n:=3) (back (m:=9) z))
      (back (m:=6) (front (n:=9) z)) (back (m:=6) (back (m:=9) z))) 16 (18+2*(18+39)+2) := by
  let E : Submodule k M.mulVecLin.ker := ⊤
  have rk := M.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,rank,Module.finrank_fin_fun] at rk
  have dim : finrank k E=3 := by rw [show E=⊤ from rfl,finrank_top];omega
  obtain ⟨S,cx,cd,on⟩ := quadricRadical_subsystemFreeSupport M B bh ess E (by omega)
  rw [dim] at cd
  let row : Bool → ℝ × ℕ := fun b ↦ if b then (11/2,4) else (9/2,0)
  let supp : Bool → Set (Vec (Alg k) (9+9)) := fun b ↦ if b then S else Set.univ
  apply fitsFifth_of_finiteSupports (b:=39) row supp
  · intro i;cases i <;> norm_num [row]
  · intro i;cases i <;> decide
  · intro i;cases i with
    | false => exact NineRegular.wholeSize.enlarge (by decide)
    | true => exact cx
  · intro i;cases i with
    | false => exact Or.inr ⟨by decide,by simp [supp,row,affineDim_univ]⟩
    | true => exact cd
  intro z
  let h := front (n:=9) z
  let w := back (m:=9) z
  let d := front (m:=6) (n:=3) h
  let v := front (m:=6) (n:=3) w
  let p := back (m:=6) (n:=3) h
  let l := back (m:=6) (n:=3) w
  let q := residueSize k
  have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  have size (b r : k) (nz : b+r≠0) := quadricRadical_uncontractedLevels M sym B bh ess (by omega) unc d v p b r nz
  by_cases free : ∀ c : M.mulVecLin.ker,c.val ⬝ᵥ v=0 ∧ eval p (quadricRadicalOutputMap M B c)=0
  · refine ⟨true,?_,?_⟩
    · have hit := on d v p l (fun c _ ↦ free c)
      rw [show Fin.append d p=h from Fin.append_castAdd_natAdd,show Fin.append v l=w from Fin.append_castAdd_natAdd,
        show Fin.append h w=z from Fin.append_castAdd_natAdd] at hit
      exact hit
    · have bound := quadricRegularCentre_bound_of_fibreCard F M sym B C model O ψ nt odd d v p l (8*q) (by positivity)
        (fun b r den ↦ by change _≤8*(Fintype.card k:ℝ);exact_mod_cast (size b r den).1)
      rw [rank] at bound
      change _≤16*q^(11/2:ℝ)
      rw [show (11/2:ℝ)=1+(6-3/2) by norm_num,Real.rpow_add qp,Real.rpow_one,←mul_assoc]
      exact bound.trans (mul_le_mul_of_nonneg_right (by linarith : 8*q≤16*q) (Real.rpow_nonneg qp.le _))
  · refine ⟨false,Set.mem_univ _,?_⟩
    have bound := quadricRegularCentre_scalarSweep_bound F M sym B C model O ψ nt odd d v p l free 1 (by norm_num)
      (fun b r den ↦ by rw [mul_one];change _≤8*(Fintype.card k:ℝ);exact_mod_cast (size b r den).1)
      (fun b r den active ↦ by rw [mul_one];exact_mod_cast (size b r den).2 active)
    rw [rank] at bound
    change ‖quadricRegularCentreScalarPiece F O ψ d v p l‖≤16*q^(9/2:ℝ)
    simpa only [mul_one,Nat.cast_ofNat,show (6:ℝ)-3/2=9/2 by norm_num] using bound

end DimensionGrowth
