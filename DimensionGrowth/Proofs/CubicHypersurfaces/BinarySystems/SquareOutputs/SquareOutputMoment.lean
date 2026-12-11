/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SquareMomentFrequency
public import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SquareMomentPairBudget
import Mathlib.Algebra.CharP.Algebra

/-! The quadric-span count in effective rank nine. The fourth moment of the square-output phase over the
original nine frequencies, with its endpoint mask and trace character. -/

public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem squareOutputMoment_baseField (gauss : Claim.inverseDifference) {k : Type} [Field k] [Fintype k]
    (ψ : AddChar k ℂ) (A : Mat k 6) (b : Fin 6 → Poly k 2) (d : Poly k 3) (σ ρ p : k)
    (char : 3 < ringChar k) (nontriv : ψ ≠ 1) (hs : σ ≠ 0) (sym : A.IsSymm) (det : A.det ≠ 0)
    (hb : ∀ i, (b i).IsHomogeneous 2) (hd : d.IsHomogeneous 3) (e : Vec k 6) (ne : e ≠ 0)
    (square : ∀ i, b i = C (e i)*X 0^2) (lead : squareW3 d ≠ 0 ∨ squareLinearZ d ≠ 0) :
    ∑ v : Vec k 6, ∑ l : Vec k 3, ‖inverseSum ψ A b d σ ρ p v l‖^4 ≤ 18 * residueSize k^15 := by
  classical
  let q := residueSize k
  have hq : 0 ≤ q := by unfold q residueSize; positivity
  have odd : ringChar k ≠ 2 := by omega
  have zero := squareMoment_zeroReduction ψ nontriv A b d σ ρ p hs (Ring.two_ne_zero odd)
    sym det hb e ne square
  have budget := squareMomentPairBudget ψ nontriv char d hd σ hs lead
  have low : ‖∑ t, zeroInverseQuartet ψ A b d σ ρ p t‖ ≤ q^6 * (17*q^6) :=
    zero.trans (mul_le_mul_of_nonneg_left budget (pow_nonneg hq _))
  apply (inverseMoment_signedReduction gauss ψ A b d σ ρ p odd nontriv hs sym det hb).trans
  calc
    _ ≤ q^15 + q^3 * (q^6 * (17*q^6)) :=
      add_le_add_right (mul_le_mul_of_nonneg_left low (pow_nonneg hq _)) _
    _ = _ := by dsimp only [q]; ring

/-- The coefficient alternative and the nontrivial character both persist
over every finite extension of the field of definition. -/
theorem squareOutputMoment_of_inverseDifference (gauss : Claim.inverseDifference) : Claim.squareOutputMoment := by
  classical
  refine ⟨3,18,?_⟩
  intro k _ _ ch ψ A b d σ ρ p nontriv sym det scalars hb hd shape E _ _ _ _
  obtain ⟨⟨e,ne,square⟩,lead⟩ := shape
  let ι := algebraMap k E
  have char : 3 < ringChar E := by rwa [← Algebra.ringChar_eq k E]
  have ψE : extendChar (E := E) ψ ≠ 1 := by
    obtain ⟨a,ha⟩ := AddChar.ne_one_iff.mp nontriv
    obtain ⟨x,hx⟩ := Algebra.trace_surjective k E a
    exact AddChar.ne_one_iff.mpr ⟨x,by simpa [extendChar,hx] using ha⟩
  have hs : σ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul scalars)
  apply squareOutputMoment_baseField gauss (extendChar ψ) (A.map ι) _ _ _ _ _ char ψE
    ((map_ne_zero ι).mpr hs) (sym.map ι)
    (fun z ↦ (map_ne_zero ι).mpr det ((ι.map_det A).trans z)) (fun i ↦ (hb i).map ι) (hd.map ι)
    (fun i ↦ ι (e i))
  · intro zero
    exact ne (funext fun i ↦ (map_eq_zero ι).mp (congrFun zero i))
  · intro i
    simp [square,ι]
  · change squareW3 d ≠ 0 ∨ squareLinearZ d ≠ 0 at lead
    obtain ⟨cubic,linear,_⟩ := squareMomentCubic_map ι d 0
    rw [cubic,linear]
    exact lead.imp (map_ne_zero ι).mpr (map_ne_zero ι).mpr

theorem squareOutputMoment : Claim.squareOutputMoment := squareOutputMoment_of_inverseDifference inverseDifference

end DimensionGrowth
