/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarLastRow

/-! Assembly of the five per-shift bounds of the polar pencil estimates in singular codimension
four. Only the four rows on shifts of rank at least two with their actual midpoint data preserved
remain. Those rows may impose further global prime tests. -/

@[expose] public noncomputable section
open MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth

/-- The two subsets whose cardinalities come from number-field estimates:
the exceptional midpoint shifts in row three and the rank-two cubic
shifts in row four, in the actual residue geometry. -/
def fourPolarArithmeticShifts {K k : Type} [Field K] [NumberField K] [Field k] {n : ℕ}
    (F : Poly (𝓞 K) n) (I J : Ideal (𝓞 K)) (B : ℝ) (b : ℕ) (ρ : 𝓞 K →+* k)
    (i : Fin 4) : Set (Vec (𝓞 K) n) :=
  if i.val=2 then {h ∈ shiftPool (K:=K) n I B | preservesPolarShift K F h J ∧
    ρ ∘ h ∈ exceptionalT (map ρ F) b}
  else if i.val=3 then {h ∈ shiftPool (K:=K) n I B | preservesPolarShift K F h J ∧
    eval (ρ ∘ h) (map ρ F)=0 ∧ (hessian (map ρ F) (ρ ∘ h)).rank≤2}
  else ∅

/-- The local rows may omit the two arithmetically counted subsets
from their cardinality bounds. Every point of each group must still
obey its correlation bound. -/
def FourPolarRetainedTable (omitArithmetic : Bool) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n b : ℕ) (A η : ℝ), 10≤n → n=b+6 → 1≤A → 0<η →
    ∃ U W B₀ : ℝ, ∀ B ≥ B₀, ∀ F : Poly (𝓞 K) n,
      let f := map (algebraMap (𝓞 K) K) F
      let L := B^(1/5:ℝ)
      geoForm 3 f → singularCodim f 4 → n-effective f<b → shortFree f (A*B) →
      largeCoefficients f (A*B^(19/25:ℝ)) →
      CardBound (zeroBox f B) (U*B^((n:ℝ)-2+η)) ∨
      ∃ I ∈ primeDyad K (B^(4/5:ℝ)), ∃ z : 𝓞 K, z≠0 ∧ ((Ideal.span {z}).absNorm:ℝ)≤B^W ∧
        ∀ J, ∀ big : J∈primeDyad K (B^(6/5:ℝ)), J.absNorm.Prime → J≠I → z∉J →
          letI : J.IsMaximal := big.2.1.isMaximal big.1
          letI := Ideal.Quotient.field J
          let ρ := Ideal.Quotient.mk J
          let G := map ρ F
          geoForm 3 G → polarDisplacementSpecializes (geometric f) (geometric G) →
          ∃ groups : Fin 4 → Set (Vec (𝓞 K) n),
            (∀ h∈shiftPool (K:=K) n I B, h≠0 → preservesPolarShift K F h J →
              1<(hessian G (ρ ∘ h)).rank → ∃ i, h∈groups i) ∧
            ∀ i, CardBound (if omitArithmetic then groups i \ fourPolarArithmeticShifts F I J B b
                ((algebraMap (𝓞 K ⧸ J) (Alg (𝓞 K ⧸ J))).comp ρ) i else groups i)
              (U*L^((n:ℝ)-(![0,1,3,5,6]:Vec ℝ 5) i.castSucc+η)) ∧
              ∀ h∈groups i, |corr F J B h| ≤ U*B^((n:ℝ)-(![16/5,3,13/5,11/5,2]:Vec ℝ 5) i.castSucc+η)

/-- All four rows before adjoining the fifth group. -/
abbrev FourPolarRetainedRows := FourPolarRetainedTable false

/-- The unconditional fifth row, including false specializations, completes the four
retained rows to give `Claim.fourPolarRows`. -/
theorem fourPolarRows_of_retainedRows (retained : FourPolarRetainedRows) : Claim.fourPolarRows := by
  intro K _ _ n b A η hn ambient hA hη
  obtain ⟨U,W,B₁,first⟩ := retained K n b A η hn ambient hA hη
  obtain ⟨V,vp,B₂,lastRow⟩ := fourPolar_lastRow K n b hn ambient A W η hA hη
  let C := max U V
  refine ⟨C,max 2 (max B₁ B₂),?_⟩
  intro F B high f geo cod vertex short coeff L
  obtain ⟨two,h₁,h₂⟩ := (max_le_iff.mp high).imp_right max_le_iff.mp
  have bo : 1≤B := by linarith
  have lp : 0≤L := Real.rpow_nonneg (zero_le_one.trans bo) _
  rcases first B h₁ F geo cod vertex short coeff with counted | ⟨I,small,z,nz,sz,rows⟩
  · exact Or.inl (counted.weaken (mul_le_mul_of_nonneg_right (le_max_left ..)
      (Real.rpow_nonneg (zero_le_one.trans bo) _)))
  obtain ⟨J,big,prime,ne,avoid,all⟩ := lastRow B h₂ I small F geo cod vertex short coeff z nz sz
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  let ρ := Ideal.Quotient.mk J
  let G := map ρ F
  let bad := {h ∈ shiftPool (K:=K) n I B | h≠0 ∧
    (¬preservesPolarShift K F h J ∨ (hessian G (ρ ∘ h)).rank≤1)}
  obtain ⟨red,dim,szBad,ampBad⟩ := all
  obtain ⟨groups,cover,amp⟩ := rows J big prime ne avoid red dim
  let S : Fin 5 → Set (Vec (𝓞 K) n) := Fin.snoc groups bad
  refine Or.inr ⟨I,small,J,big,S,?_,?_⟩
  · intro h pool nonzero
    by_cases test : preservesPolarShift K F h J ∧ 1<(hessian G (ρ ∘ h)).rank
    · obtain ⟨i,hi⟩ := cover h pool nonzero test.1 test.2
      exact ⟨i.castSucc,by simpa only [S,Fin.snoc_castSucc] using hi⟩
    · refine ⟨Fin.last 4,?_⟩
      rw [show S (Fin.last 4)=bad from Fin.snoc_last ..]
      exact ⟨pool,nonzero,or_iff_not_imp_left.mpr (fun ok ↦ le_of_not_gt (fun rank ↦ test ⟨by simpa using ok,rank⟩))⟩
  · intro i
    cases i using Fin.lastCases with
    | last =>
      rw [show S (Fin.last 4)=bad from Fin.snoc_last ..]
      refine ⟨szBad.weaken (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg lp _)),?_⟩
      intro h hh
      apply (ampBad h hh).trans
      exact mul_le_mul (le_max_right ..) (Real.rpow_le_rpow_of_exponent_le bo
        (show (n:ℝ)-2≤n-2+η by linarith)) (Real.rpow_nonneg (zero_le_one.trans bo) _)
        (vp.le.trans (le_max_right ..))
    | cast i =>
      rw [show S i.castSucc=groups i from Fin.snoc_castSucc ..]
      exact ⟨(amp i).1.weaken (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg lp _)),
        fun h hh ↦ ((amp i).2 h hh).trans (mul_le_mul_of_nonneg_right
          (le_max_left ..) (Real.rpow_nonneg (zero_le_one.trans bo) _))⟩

end DimensionGrowth
