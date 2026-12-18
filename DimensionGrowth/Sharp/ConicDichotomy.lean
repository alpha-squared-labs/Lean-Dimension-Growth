/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.ConicModel
public import DimensionGrowth.Sharp.FrameCount
public import DimensionGrowth.Sharp.ProperSurface
public import DimensionGrowth.Sharp.Transfer
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ConicProjectionHeights
import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.AuxiliaryCovers
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.FiniteProjection
import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.PlaneCurves.ResidualConicPoints
import Mathlib.Tactic

/-! Small Chow forms cost one common set of planes. On all remaining
conics we gain a twentieth of a power of the point height. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial Height
namespace DimensionGrowth
open SharpConic SharpQuartic

def Claim.sharpConicHeight : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (η : ℝ), 0 < η →
    ∃ C > (0:ℝ), ∀ (V : Set (Vec (Alg K) 4)) (Ψ : Poly K 6),
    smoothConic (K:=K) V → chowConic V Ψ → ∀ T ≥ (2:ℝ), CardBound (atHeight (descPoints (K:=K) V) T)
      (C*T^η*(1+T*coeffHeight Ψ^(-1/4:ℝ)))

theorem Result.sharpConicHeight : Claim.sharpConicHeight :=
  residualConic_pointCount conicProjections surfaceAndConicCovers

def Claim.sharpConicPlane : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ C ≥ (1:ℝ),
    ∀ I : Ideal (Poly K 4), IsProjectiveIdeal I → DimDegree I 1 2 →
      finrank K (Submodule.span K (Projectivization.rep '' idealPoints I)) = 3 →
      ∃ (U : Submodule K (Vec K 4)) (Ψ : Poly K 6), finrank K U = 3 ∧
        idealPoints I ⊆ linearPoints U ∧ smoothConic (K:=K) (zeroLocus (Alg K) I) ∧
        chowConic (zeroLocus (Alg K) I) Ψ ∧ planeHeight U ^ 4 ≤ C * coeffHeight Ψ ^ 3

theorem Result.sharpConicPlane : Claim.sharpConicPlane := by
  intro K _ _
  obtain ⟨a,ha,upper⟩ := SharpConic.bound K
  refine ⟨a,ha,?_⟩
  intro I prime degree rank
  obtain ⟨y,Q,Ψ,ny,hom,sub,val,smooth,geo,chow⟩ := SharpConic.model finiteProjection I prime degree rank
  have h := hyperplane_height_le_givenNormal (plane y) y ny rfl
  exact ⟨plane y,Ψ,dimension ny,fun _ h ↦ sub _ h,geo,chow,
    (pow_le_pow_left₀ (mulHeight_pos _).le h 4).trans (upper ny hom chow.1 val smooth)⟩

def Claim.sharpConicDichotomy : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], ∃ A ≥ (1:ℝ), ∃ C > (0:ℝ),
    ∀ I : Ideal (Poly K 4), IsProjectiveIdeal I → DimDegree I 1 2 →
      finrank K (Submodule.span K (Projectivization.rep '' idealPoints I)) = 3 →
      ∀ B ≥ (2:ℝ), (∃ U : Submodule K (Vec K 4), finrank K U = 3 ∧
          planeHeight U ≤ A*B^(33/200:ℝ) ∧ idealPoints I ⊆ linearPoints U) ∨
        CardBound (atHeight (idealPoints I) B) (C*B^(19/20:ℝ))

theorem Result.sharpConicDichotomy : Claim.sharpConicDichotomy := by
  intro K _ _
  obtain ⟨A,ha,planes⟩ := Result.sharpConicPlane K
  obtain ⟨c,hc,count⟩ := Result.sharpConicHeight K (1/200) (by norm_num)
  refine ⟨A,ha,2*c,by positivity,?_⟩
  intro I prime degree rank B hb
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  obtain ⟨U,Ψ,dim,mem,smooth,chow,price⟩ := planes I prime degree rank
  by_cases h : coeffHeight Ψ ≤ B^(11/50:ℝ)
  · left
    refine ⟨U,dim,?_,mem⟩
    apply le_of_pow_le_pow_left₀ (n:=4) (by decide) (by positivity)
    calc
      _ ≤ _ := price
      _ ≤ A^4 * (B^(11/50:ℝ))^3 := mul_le_mul (le_self_pow₀ ha (by decide))
        (pow_le_pow_left₀ (mulHeight_pos _).le h 3) (by unfold coeffHeight; positivity) (by positivity)
      _ = _ := by rw [mul_pow,←Real.rpow_mul_natCast bp.le,←Real.rpow_mul_natCast bp.le]; norm_num
  right
  have inside : idealPoints I ⊆ descPoints (K:=K) (zeroLocus (Alg K) I) := by
    intro q h g hg
    let ι := algebraMap K (Alg K)
    have eq : eval₂Hom (RingHom.id K) q.rep g = 0 := h g hg
    have lift := congrArg ι eq
    rw [map_eval₂Hom,RingHom.comp_id,map_zero] at lift
    exact lift
  have saving : B*coeffHeight Ψ^(-1/4:ℝ) ≤ B^(189/200:ℝ) := calc
    _ ≤ B*(B^(11/50:ℝ))^(-1/4:ℝ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity) (le_of_not_ge h) (by norm_num)) bp.le
    _ = _ := by rw [←Real.rpow_mul bp.le]
                nth_rw 1 [← Real.rpow_one B]
                rw [←Real.rpow_add bp]; norm_num
  refine ((count _ Ψ smooth chow B hb).subset (show atHeight (idealPoints I) B ⊆ _ from
    fun _ h ↦ ⟨inside h.1,h.2⟩)).weaken ?_
  calc
    _ ≤ c*B^(1/200:ℝ)*(2*B^(189/200:ℝ)) := mul_le_mul_of_nonneg_left
      (by linarith [Real.one_le_rpow bo (by norm_num : (0:ℝ) ≤ 189/200)]) (by positivity)
    _ = _ := by rw [show (19/20:ℝ) = 1/200+189/200 by norm_num,Real.rpow_add bp]; ring

end DimensionGrowth
