/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarLastRow

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarRetainedRows
public import DimensionGrowth.Sharp.ShiftLocal
public import DimensionGrowth.Sharp.ShiftFailure
import Mathlib.Tactic

/-! Exact endpoint. Adapted from FourPolarRetainedRows. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.SharpShift

def Rows : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n b : ℕ) (A : ℝ), 10 ≤ n → n=b+6 → 1 ≤ A → sharpHypersurfaceAt K (n-3) 3 →
    ∃ C B₀ : ℝ, ∀ (F : Poly (Integers K) n) (B : ℝ), B₀ ≤ B →
    let f := MvPolynomial.map (algebraMap (Integers K) K) F
    geoForm 3 f → singularCodim f 4 → n-effective f < b → shortFree f (A*B) →
    largeCoefficients f (A*B^(19/25:ℝ)) →
    let L := B^(1/5:ℝ)
    CardBound (zeroBox f B) (C*B^((n:ℝ)-2+0)) ∨
    ∃ I ∈ primeDyad K (B^(4/5:ℝ)), ∃ J ∈ primeDyad K (B^(6/5:ℝ)),
      ∃ groups : Fin 5 → Set (Vec (Integers K) n),
      (∀ h ∈ shiftPool (K := K) n I B, h ≠ 0 → ∃ i, h ∈ groups i) ∧
      ∀ i : Fin 5, CardBound (groups i) (C*L^((n:ℝ)-(![0,1,3,5,6]:Vec ℝ 5) i+0)) ∧
        ∀ h ∈ groups i, |corr F J B h| ≤ C*B^((n:ℝ)-(![16/5,3,13/5,11/5,2]:Vec ℝ 5) i+0)

theorem assemble (kept : Table false) : Rows := by
  intro K _ _ n b A hn ambient hA prev
  obtain ⟨U,W,B₁,first⟩ := kept K n b A hn ambient hA prev
  obtain ⟨V,vp,B₂,lastRow⟩ := lastRow K n b hn ambient A W hA
  let C := max 1 U + V
  have uc : U ≤ C := (le_max_right ..).trans (le_add_of_nonneg_right vp.le)
  have vc : V ≤ C := le_add_of_nonneg_left (zero_le_one.trans (le_max_left ..))
  refine ⟨C,max 2 (max B₁ B₂),?_⟩
  intro F B high f geo cod vertex short coeff L
  obtain ⟨two,h₁,h₂⟩ := (max_le_iff.mp high).imp_right max_le_iff.mp
  have bo : 1≤B := by linarith
  have lp : 0≤L := Real.rpow_nonneg (zero_le_one.trans bo) _
  rcases first B h₁ F geo cod vertex short coeff with counted | ⟨I,small,z,nz,sz,rows⟩
  · exact Or.inl (counted.weaken (mul_le_mul_of_nonneg_right uc
      (Real.rpow_nonneg (zero_le_one.trans bo) _)))
  obtain ⟨J,big,prime,ne,avoid,all⟩ := lastRow B h₂ I small F geo cod vertex short coeff z nz sz
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  let ρ := Ideal.Quotient.mk J
  let G := map ρ F
  let bad := {h ∈ shiftPool (K:=K) n I B | h≠0 ∧
    (hessian G (ρ ∘ h)).rank≤1}
  obtain ⟨red,dim,Fsize,szBad,ampBad⟩ := all
  obtain ⟨groups,cover,amp⟩ := rows J big prime ne avoid red dim
  let S : Fin 5 → Set (Vec (𝓞 K) n) := Fin.snoc groups bad
  refine Or.inr ⟨I,small,J,big,S,?_,?_⟩
  · intro h pool nonzero
    by_cases test : 1<(hessian G (ρ ∘ h)).rank
    · obtain ⟨i,hi⟩ := cover h pool nonzero test
      exact ⟨i.castSucc,by simpa only [S,Fin.snoc_castSucc] using hi⟩
    · refine ⟨Fin.last 4,?_⟩
      rw [show S (Fin.last 4)=bad from Fin.snoc_last ..]
      exact ⟨pool,nonzero,le_of_not_gt test⟩
  · intro i
    cases i using Fin.lastCases with
    | last =>
      rw [show S (Fin.last 4)=bad from Fin.snoc_last ..]
      refine ⟨szBad.weaken (mul_le_mul_of_nonneg_right vc (Real.rpow_nonneg lp _)),?_⟩
      intro h hh
      apply (ampBad h hh).trans
      rw [add_zero]
      exact mul_le_mul_of_nonneg_right vc (Real.rpow_nonneg (zero_le_one.trans bo) _)
    | cast i =>
      rw [show S i.castSucc=groups i from Fin.snoc_castSucc ..]
      refine ⟨?_,fun h hh ↦ ((amp i).2 h hh).trans (mul_le_mul_of_nonneg_right
          uc (Real.rpow_nonneg (zero_le_one.trans bo) _))⟩
      have lo : 1≤L := Real.one_le_rpow bo (by norm_num)
      have q : (n:ℝ)-5 ≤ (n:ℝ)-(![0,1,3,5,6]:Vec ℝ 5) i.castSucc+0 := by
        fin_cases i <;> norm_num [Fin.castSucc] <;> linarith
      have extra := Fsize.weaken (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le lo q) vp.le)
      have union := (amp i).1.union extra
      rw [←add_mul] at union
      apply (union.weaken (mul_le_mul_of_nonneg_right (add_le_add (le_max_right 1 U) le_rfl)
        (Real.rpow_nonneg lp _))).subset
      intro h hh
      by_cases good : h ∈ failed F I J B
      · exact Or.inr good
      · exact Or.inl ⟨hh,good⟩

end DimensionGrowth.SharpShift
