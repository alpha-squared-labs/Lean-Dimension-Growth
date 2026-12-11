/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantLevelFiveLowGeometry
public import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantCosetDualProjection
public import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantCosetLevelSixLine

/-! The complete rank-one displacement and low-frequency terms of
the level-five line count in the original sixteen coordinates. -/

@[expose] public noncomputable section
open Matrix Module
open scoped Classical
namespace DimensionGrowth

def determinantLevelFiveLow {E : Type} [Field E] (H A : Mat E 3) : Prop :=
  A.rank≤1 ∨ (H.rank=1 ∧ (A*H=0 ∨ H*A=0))

theorem determinantLevelFiveLow_of_rankOne {E : Type} [Field E] (H A : Mat E 3) (rank : H.rank=1) :
    detExceptional 5 H A ↔ determinantLevelFiveLow H A := by
  have singular : H.det=0 := by
    by_contra regular
    have full := Matrix.rank_of_isUnit H ((Matrix.isUnit_iff_isUnit_det H).mpr (isUnit_iff_ne_zero.mpr regular))
    rw [Fintype.card_fin,rank] at full
    contradiction
  simp [detExceptional,determinantLevelFiveLow,rank,singular]

theorem determinantCoset_shiftTrace {k E : Type} [Field k] [Fintype k] [Field E] [Algebra k E]
    (F : Poly k 8) (U : Vec k 8 →ₗ[k] Mat E 3) (N A : Mat E 3) (model : matrixPresentation F U N)
    (ω : Vec k 8) (trace : ∀ x,algebraMap k E (dot ω x)=(A*U x).trace) (t : k) :
    ∀ x, algebraMap k E (dot ω x)=((A+t • N)*U x).trace := by
  intro x
  have mem : U x∈Set.range U := ⟨x,rfl⟩
  rw [model.2.1] at mem
  simp only [add_mul,Matrix.smul_mul,trace_add,trace_smul,mem.2,smul_zero,add_zero]
  exact trace x

theorem determinantCoset_levelFiveLowRow :
    ∃ b, ∀ (k E : Type) [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E] [NeZero (2:E)]
      (F : Poly k 8) (U : Vec k 8 →ₗ[k] Mat E 3) (N : Mat E 3),
      matrixPresentation F U N → 2≤N.rank → finrank k E=1 ∨ finrank k E=2 →
      ∃ S T : Set (Vec (Alg k) (8+8)), complexity S b ∧ codimAtLeast S 2 ∧ complexity T b ∧ codimAtLeast T 6 ∧
        ∀ (z : Vec k (8+8)) (A : Mat E 3), (∀ x,algebraMap k E (dot (back z) x)=(A*U x).trace) →
          ((Finset.univ.filter (fun t : k ↦ determinantLevelFiveLow (U (front z)) (A+t • N))).card : ℝ)*
            residueSize k^5/residueSize k ≤
            (if extendVec (algebraMap k (Alg k)) z∈S then 2*residueSize k^4 else 0)+
            (if extendVec (algebraMap k (Alg k)) z∈T then residueSize k^5 else 0) := by
  obtain ⟨b,geo⟩ := determinantLevelFive_lowGeometry
  refine ⟨b,?_⟩
  intro k E _ _ _ _ _ _ F U N model high degree
  have nz : N≠0 := by rintro rfl; rw [rank_zero] at high; omega
  obtain ⟨φ,V,L,R,inj,base,orth,_,_,dual⟩ := determinantCoset_dualProjection F U N model nz degree
  have normal : N.map φ≠0 := by
    intro eq
    apply nz
    ext i j
    exact φ.injective ((congrFun (congrFun eq i) j).trans φ.map_zero.symm)
  obtain ⟨S,T,cS,dS,cT,dT,lower,upper⟩ := geo (Alg k) V L (N.map φ) inj normal orth
  refine ⟨S,T,cS,dS,cT,dT,fun z A trace ↦ ?_⟩
  let ι := algebraMap k (Alg k)
  let w := extendVec ι z
  let h : Vec k 8 := front z
  let ω : Vec k 8 := back z
  let H := U h
  let B (t : k) := A+t • N
  let C := Finset.univ.filter (fun t : k ↦ determinantLevelFiveLow H (B t))
  have coord (t : k) : Fin.append (extendVec ι h) (L ((B t).map φ))=w := by
    rw [dual ω (B t) (determinantCoset_shiftTrace F U N A model ω trace t)]
    exact @Fin.append_castAdd_natAdd 8 8 (Alg k) w
  have kill (G M : Mat E 3) (nil : G*M=0) : G.map φ*M.map φ=0 := by
    rw [←show (G*M).map φ=G.map φ*M.map φ from Matrix.ext fun a b ↦ φ.toRingHom.map_matrix_mul G M a b,nil]
    ext a b
    exact φ.map_zero
  let q := residueSize k
  have qpos : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  have nonnegS : 0≤(if w∈S then 2*q^4 else 0) := by split_ifs <;> positivity
  have nonnegT : 0≤(if w∈T then q^5 else 0) := by split_ifs <;> positivity
  have wt : (C.card:ℝ)*q^5/q=(C.card:ℝ)*q^4 := by
    rw [show q^5=q^4*q by ring,←mul_assoc,mul_div_cancel_right₀ _ qpos.ne']
  change (C.card:ℝ)*q^5/q≤(if w∈S then 2*q^4 else 0)+(if w∈T then q^5 else 0)
  rw [wt]
  by_cases hit : ∃ t : k, H.rank=1 ∧ (B t*H=0 ∨ H*B t=0)
  · obtain ⟨t,rank,product⟩ := hit
    have hv : V (extendVec ι h)=H.map φ := base h
    have inside := upper (extendVec ι h) ((B t).map φ)
      (hv ▸ (determinantFrame_rankMap φ.toRingHom H).trans rank)
      (hv ▸ product.imp (kill (B t) H) (kill H (B t)))
    rw [coord] at inside
    simp only [inside,ite_true]
    have small : (C.card:ℝ)≤q := Nat.cast_le.mpr C.card_le_univ
    exact (mul_le_mul_of_nonneg_right small (pow_nonneg qpos.le _)).trans
      ((show q*q^4=q^5 by ring).le.trans (le_add_of_nonneg_left nonnegS))
  · have low {t : k} (mem : t∈C) : (B t).rank≤1 := ((Finset.mem_filter.mp mem).2).resolve_right (fun p ↦ hit ⟨t,p⟩)
    have bound : C.card≤2 := (Finset.card_le_card (show C⊆Finset.univ.filter (fun t : k ↦ (B t).rank<2) from
      fun _ mem ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.lt_succ_of_le (low mem)⟩)).trans
        (determinantCoset_lowRankLine A N high)
    by_cases some : C.Nonempty
    · obtain ⟨t,mem⟩ := some
      have inside := lower (extendVec ι h) ((B t).map φ) ((determinantFrame_rankMap φ.toRingHom (B t)).trans_le (low mem))
      rw [coord] at inside
      simp only [inside,ite_true]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast bound : (C.card:ℝ)≤2) (pow_nonneg qpos.le _)).trans
        (le_add_of_nonneg_right nonnegT)
    · rw [Finset.not_nonempty_iff_eq_empty.mp some,Finset.card_empty,Nat.cast_zero,zero_mul]
      exact add_nonneg nonnegS nonnegT

end DimensionGrowth
