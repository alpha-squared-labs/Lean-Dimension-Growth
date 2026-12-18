/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.NormalSectionSingularPoints
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.LatticeMinima

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.InitialSectionCounts
public import DimensionGrowth.Sharp.PrefixEstimate
public import DimensionGrowth.Sharp.ThroughPlane
import Mathlib.Tactic

/-! Exact endpoint. Adapted from InitialSectionCounts. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth
open SharpPlane SharpCaps SharpQuartic


/-- A smooth point determines either a short contained line or an integral
quartic surface section. Only the last m normals pay for the latter. -/
def Claim.quarticIntegralSection : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (m : ℕ), ∃ A ≥ (1:ℝ),
    ∀ F : Poly K (m+4), geoForm 4 F → ∀ B ≥ (1:ℝ), ∀ p ∈ atHeight (hypersurface F) B,
      gradientAt F p.rep ≠ 0 → B^(normalPower ↑(m+3:ℕ)) ≤ firstNormal p →
      (∃ U ∈ onLines F, planeHeight U ≤ A*B^(1-1/((m+3:ℕ):ℝ)) ∧ p ∈ linearPoints U) ∨
      (∃ W : Submodule K (Vec K (m+4)), finrank K W = 4 ∧ p ∈ linearPoints W ∧
        ¬ SharpPencil.bad F 4 W ∧ planeHeight W ≤ A*B^(sectionPower ↑(m+3:ℕ)))

set_option maxHeartbeats 600000 in
theorem Result.quarticIntegralSection : Claim.quarticIntegralSection := by
  intro K _ _ m
  obtain ⟨A,hA,obtainW⟩ := throughPlane K m 4 (by decide)
  obtain ⟨C,hC,tail⟩ := prefixEstimate K m
  obtain ⟨E,hE,small⟩ := minimumPrefix_height latticeMinima K (m+3) (m+2) (by omega) (by omega)
  obtain ⟨_,_,frame⟩ := pointAnnihilator_orderedFrame latticeMinima K (m+3)
  refine ⟨max E (A*C), hE.trans (le_max_left ..), ?_⟩
  intro F geo B hB p hp sm long
  obtain ⟨z,ind,sp,order,widths,_⟩ := frame p
  let j := Fin.castLE (by omega : m+1 ≤ m+3)
  let v := z ∘ j
  have hx (i) : v i ⬝ᵥ p.rep = 0 := by
    have mem : v i ∈ coordinateAnnihilator (K ∙ p.rep) := by
      rw [← sp]
      exact Submodule.subset_span ⟨j i,rfl⟩
    exact (mem_coordinateAnnihilator _ _).mp mem _ (Submodule.mem_span_singleton_self _)
  by_cases proper : ∃ y : Vec K (m+4), eval y F ≠ 0 ∧ ∀ i, v i ⬝ᵥ y = 0
  · obtain ⟨y,hy,ker⟩ := proper
    have li : LinearIndependent K v := ind.comp j (fun i k e ↦ Fin.ext (congrArg (@Fin.val (m+3)) e))
    have mono : Monotone (pointNormalWidth p ∘ j) := order.comp (fun _ _ h ↦ h)
    obtain ⟨W,rk,mem,good,short⟩ := obtainW F geo v _ li mono (fun i ↦ widths (j i))
      p.rep y hp.1 sm hy hx ker
    refine Or.inr ⟨W,rk,mem,good,short.trans ?_⟩
    refine (mul_le_mul_of_nonneg_left (tail p B hB hp.2 long) (zero_le_one.trans hA)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg (zero_le_one.trans hB) _)
  · let U := coordinateAnnihilator (normalPrefix z (m+2))
    have rk := coordinateAnnihilator_rank (normalPrefix z (m+2))
    rw [normalPrefix_rank z ind (by omega)] at rk
    change m+2 + finrank K U = m+4 at rk
    have dim : finrank K U = 2 := by omega
    refine Or.inl ⟨U,⟨dim,?_⟩,?_,?_⟩
    · intro y member
      by_contra ne
      apply proper
      refine ⟨y,ne,fun i ↦ ?_⟩
      rw [dotProduct_comm]
      apply (mem_coordinateAnnihilator _ _).mp member
      exact Submodule.subset_span ⟨j i,show i.val < m+2 by omega,rfl⟩
    · have b := small p z ind (fun i ↦ (widths i).2) B hB hp.2
      rw [show ((m+2:ℕ):ℝ)/↑(m+3:ℕ) = 1-1/((m+3:ℕ):ℝ) by push_cast; field_simp; ring] at b
      exact b.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (Real.rpow_nonneg (zero_le_one.trans hB) _))
    · apply (mem_coordinateAnnihilator _ _).mpr
      intro x hx'
      rw [dotProduct_comm]
      apply (mem_coordinateAnnihilator _ _).mp _ _ (Submodule.mem_span_singleton_self _)
      exact ((normalPrefix_mono z (show m+2 ≤ m+3 by omega)).trans_eq
        ((normalPrefix_full z).trans sp)) hx'

end DimensionGrowth
