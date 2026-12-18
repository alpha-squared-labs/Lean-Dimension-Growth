/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.MinimumFrameCoordinates
public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.SpanCoordinates

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.FrameSectionPoints
public import DimensionGrowth.Sharp.ConicSpecial
public import DimensionGrowth.Sharp.ConicPair
public import DimensionGrowth.Sharp.ConicFamilySum
import Mathlib.Tactic

/-! Exact endpoint. Adapted from FrameSectionPoints. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth
open SharpConic


def quarticConics {K : Type} [Field K] [NumberField K] (F : Poly K 4) :=
  {I : Ideal (Poly K 4) | IsProjectiveIdeal I ∧ DimDegree I 1 2 ∧ F ∈ I ∧
    finrank K (Submodule.span K (Projectivization.rep '' idealPoints I)) = 3}

/-- The count concerns the actual conics that can arise in a cut.
No dimension or degree bound on the full Chow parameter scheme is needed. -/
def Claim.quarticBadConicPlanes : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ C > (0:ℝ), ∀ F : Poly K 4, geoForm 4 F →
    ∃ Ψ : Ideal (Poly K 4) → Poly K 6,
      (∀ I ∈ quarticConics F, smoothConic (K:=K) (zeroLocus (Alg K) I) ∧
        chowConic (zeroLocus (Alg K) I) (Ψ I)) ∧
      ∀ R ≥ (1:ℝ), CardBound {I ∈ quarticConics F | coeffHeight (Ψ I) ≤ R} (C*R^(9/4:ℝ))

set_option maxHeartbeats 600000 in
theorem Result.quarticBadConicPlanes : Claim.quarticBadConicPlanes := by
  intro K _ _
  obtain ⟨A,ha,model⟩ := badModel K
  obtain ⟨M,hm,count⟩ := sharpBadHyperplanes K 3 4 (by decide) (by decide)
  refine ⟨M*A^3*2,by positivity,?_⟩
  intro F geo
  choose y P data using fun i : quarticConics F ↦ model F geo i.val i.property.1 i.property.2.1
    i.property.2.2.1 i.property.2.2.2
  let Ψ (I : Ideal (Poly K 4)) := if h : I ∈ quarticConics F then P ⟨I,h⟩ else 0
  have eq (i : quarticConics F) : Ψ i.val = P i := dite_eq_left i.property
  refine ⟨Ψ,?_,?_⟩
  · intro I hI
    let i : quarticConics F := ⟨I,hI⟩
    have a := data i
    rw [show Ψ I = P i from eq i]
    exact ⟨a.2.2.2.1,a.2.2.2.2.1⟩
  intro R hR
  have rp := zero_lt_one.trans_le hR
  let D := A*R^(3/4:ℝ)
  have hd : 1 ≤ D := one_le_mul_of_one_le_of_one_le ha (Real.one_le_rpow hR (by norm_num))
  rw [show M*A^3*2*R^(9/4:ℝ) = M*D^3*2 by
    rw [show D=A*R^(3/4:ℝ) from rfl,mul_pow,←Real.rpow_mul_natCast rp.le]
    norm_num
    ring]
  refine cardBound_of_set_cover (count F geo D hd) _ (fun U ↦ conicsInPlane F U.val) ?_
    (by norm_num) (fun U ↦ twoConics geo _)
  rintro I ⟨hI,small⟩
  let i : quarticConics F := ⟨I,hI⟩
  obtain ⟨ny,mem,bad,_,_,height⟩ := data i
  rw [show Ψ I = P i from eq i] at small
  have le : planeHeight (plane (y i)) ≤ D := by
    apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (zero_le_one.trans hd)
    calc
      _ ≤ A^4 * R^3 := height.trans (mul_le_mul (le_self_pow₀ ha (by decide))
        (pow_le_pow_left₀ (Height.mulHeight_pos _).le small 3)
        (pow_nonneg (Height.mulHeight_pos _).le _) (by positivity))
      _ = D^4 := by
        unfold D
        rw [mul_pow,← Real.rpow_mul_natCast rp.le]
        norm_num
  exact ⟨⟨_,dimension ny,le,bad⟩,hI.1,hI.2.1,hI.2.2.1,y i,ny,rfl,mem⟩

end DimensionGrowth
