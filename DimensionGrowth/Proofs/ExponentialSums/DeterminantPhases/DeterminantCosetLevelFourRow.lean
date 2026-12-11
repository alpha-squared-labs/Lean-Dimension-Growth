/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantCosetDualProjection
public import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantLevelFourCosetGeometry
public import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantLevelFourLine

/-! The finite and dense level-four contributions on the original
sixteen coordinates of a split or Hermitian determinant section. -/

public noncomputable section
open Matrix Module
open scoped Classical
namespace DimensionGrowth

theorem determinantCoset_levelFourRow :
    ∃ b D : ℕ, ∀ (k E : Type) [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]
      [NeZero (2:E)] [NeZero (3:E)] (F : Poly k 8) (U : Vec k 8 →ₗ[k] Mat E 3) (N : Mat E 3),
      matrixPresentation F U N → N≠0 → finrank k E=1 ∨ finrank k E=2 →
      ∃ S : Set (Vec (Alg k) (8+8)), complexity S b ∧ codimAtLeast S 1 ∧
        ∀ (z : Vec k (8+8)) (A : Mat E 3), (∀ x, algebraMap k E (dot (back z) x)=(A*U x).trace) →
          ((Finset.univ.filter (fun t : k ↦ detExceptional 4 (U (front z)) (A+t • N))).card : ℝ)*
            residueSize k^4/residueSize k ≤
            D*residueSize k^3+(if extendVec (algebraMap k (Alg k)) z∈S then residueSize k^4 else 0) := by
  obtain ⟨b,geometric⟩ := determinantLevelFour_cosetGeometry
  obtain ⟨D,finite⟩ := determinantCoset_levelFourLine
  refine ⟨b,D,?_⟩
  intro k E _ _ _ _ _ _ _ F U N model nz degree
  obtain ⟨φ,V,L,R,inj,base,orth,right,kernel,dual⟩ := determinantCoset_dualProjection F U N model nz degree
  let : NeZero (3:Alg k) := ⟨by simpa only [map_ofNat,map_zero] using φ.injective.ne (NeZero.ne (3:E))⟩
  have normal : N.map φ≠0 := by
    intro eq
    apply nz
    ext i j
    exact φ.injective ((congrFun (congrFun eq i) j).trans φ.map_zero.symm)
  obtain ⟨S,cS,dS,proper⟩ := geometric (Alg k) V (N.map φ) L R inj normal orth right kernel
  refine ⟨S,cS,dS,fun z A trace ↦ ?_⟩
  let q := residueSize k
  let T := Finset.univ.filter (fun t : k ↦ detExceptional 4 (U (front z)) (A+t • N))
  have qpos : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  change (T.card : ℝ)*q^4/q ≤ D*q^3+(if _ then q^4 else 0)
  have wt : (T.card : ℝ)*q^4/q=(T.card : ℝ)*q^3 := by
    rw [show q^4=q^3*q by ring,←mul_assoc,mul_div_cancel_right₀ _ qpos.ne']
  rw [wt]
  by_cases on : extendVec (algebraMap k (Alg k)) z∈S
  · simp only [on,ite_true]
    have bound : (T.card : ℝ)≤q := Nat.cast_le.mpr T.card_le_univ
    calc
      _ ≤ q*q^3 := mul_le_mul_of_nonneg_right bound (pow_nonneg qpos.le _)
      _ = q^4 := by ring
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  · simp only [on,ite_false,add_zero]
    have witness := proper (extendVec (algebraMap k (Alg k)) z) (A.map φ) on (dual (back z) A trace)
    change ∃ t : Alg k, determinantLevelFourMask (V (extendVec (algebraMap k (Alg k)) (front z)))
      (A.map φ+t • N.map φ)≠0 at witness
    rw [base] at witness
    have bound : T.card≤D := finite k E (Alg k) φ (U (front z)) A N witness
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast bound) (pow_nonneg qpos.le _)

end DimensionGrowth
