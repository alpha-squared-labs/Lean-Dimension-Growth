/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.ChowArithmetic
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {K : Type} [Field K] [NumberField K] {n r δ d : ℕ}

def validParams (K : Type) [Field K] {r : ℕ} (F P : Poly (Alg K) 4)
    (e : Fin (r+1) ≃ ConicTestGrid) :=
  {p : Point K (r+1) | ∃ j, extendVec (algebraMap K (Alg K)) p.rep ∈ params F P e j}

end DimensionGrowth.SharpTest

namespace DimensionGrowth
open SharpTest


def Claim.sharpChowParameters : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] {r : ℕ} (e : Fin (r+1) ≃ ConicTestGrid),
    ∃ C > (0:ℝ), ∀ {F P : Poly (Alg K) 4}, F.IsHomogeneous 4 → Irreducible F →
      conicWitness F ⊤ → Sparse F P →
      ∀ R ≥ (2:ℝ), CardBound (atHeight (validParams K F P e) R) (C*R^((1:ℝ)/2))

theorem Result.sharpChowParameters : Claim.sharpChowParameters := by
  intro K _ _ r e
  obtain ⟨M,cover⟩ := Result.sharpChowCover (k:=Alg K) e
  obtain ⟨C,cp,count⟩ := Result.sharpChowArithmetic K r M
  refine ⟨(↑(r+1:ℕ):ℝ)*((M:ℝ)+1)*C,by positivity,?_⟩
  intro F P hom irr wit sp R lo
  let pts (j : Fin (r+1)) := atHeight (descPoints (K:=K) (params F P e j)) R
  have each (j : Fin (r+1)) : CardBound (pts j) (((M:ℝ)+1)*C*R^((1:ℝ)/2)) := by
    obtain ⟨l,budget,props,covers⟩ := cover hom irr.ne_zero sp j
    let V (i : Fin l.length) := atHeight (rational K (l.get i).1) R
    have bound (i : Fin l.length) : CardBound (V i) (C*R^((1:ℝ)/2)) := by
      obtain ⟨pr,pos,deg,alt⟩ := props _ (l.get_mem i)
      have cap := (List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _
        (List.mem_map_of_mem (f:=fun t : Piece (Alg K) (r+1) ↦ t.2.2) (l.get_mem i))).trans budget
      refine count pr deg pos cap ?_ R lo
      rcases alt with z|⟨eq,thick⟩
      · exact Or.inl z
      rw [eq] at deg
      exact Or.inr ⟨eq,Result.sharpChowLower hom irr wit pr deg thick⟩
    apply (cardBound_of_finite_cover _ V ?_ bound).weaken
    · have len := (l.map (fun t ↦ t.2.2)).length_nsmul_le_sum 1 (by
        intro d hd
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hd
        exact (props _ ha).2.1)
      have le : l.length ≤ M := (by simpa using len : l.length ≤
        (l.map (fun t ↦ t.2.2)).sum).trans budget
      rw [Fintype.card_fin,mul_assoc ((M:ℝ)+1)]
      exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr le).trans (by linarith))
        (mul_nonneg cp.le (Real.rpow_nonneg (by linarith) _))
    rintro p ⟨on,ht⟩
    let ι := algebraMap K (Alg K)
    have nz : extendVec ι p.rep ≠ 0 := fun z ↦ p.rep_ne_zero
      (funext fun i ↦ ι.injective ((congrFun z i).trans ι.map_zero.symm))
    obtain ⟨t,ht',mem⟩ := covers _ on nz
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ht'
    exact ⟨i,mem,ht⟩
  apply (cardBound_of_finite_cover _ pts ?_ each).weaken
  · rw [Fintype.card_fin,mul_assoc,mul_assoc,mul_assoc]
  rintro p ⟨⟨j,h⟩,ht⟩
  exact ⟨j,h,ht⟩

end DimensionGrowth
