/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineBinaryPolarClasses
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLinePencilTrace
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRadicalWitness
import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.Geometry.PlaneConicFreeLinearFibres
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagRankThree
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ScalarHeights
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import Mathlib.Algebra.MvPolynomial.Funext

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.LowPolarSingularSpaceCount
public import DimensionGrowth.Sharp.HighSpace
import Mathlib.Tactic

/-! Exact endpoint. Adapted from LowPolarSingularSpaceCount. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.SharpKernel


def smallSpaceCondition {K : Type} [Field K] [NumberField K] (k : ℕ) (A M : ℝ) : Family K 10 :=
  fun F B ↦ effective F=8 ∧ singularCodim F 3 ∧ coeffHeight F ≤ B ∧ shortFree F (M*B) ∧
    ∃ D : Submodule K (Vec K 10), finrank K D=k ∧ kernelSpace F ≤ D ∧
      (D:Set _) ⊆ singularCone F ∧ planeHeight D ≤ A*B^(price k)

theorem smallSpace (K : Type) [Field K] [NumberField K] (k : ℕ) (hk : 4 ≤ k) (lk : k ≤ 6)
    (A : ℝ) (unit : 1 ≤ A) : ∃ M ≥ (1:ℝ), sharp K 10 (smallSpaceCondition k A M) := by
  let I := LinearEquiv.refl K (Vec K 10)
  obtain ⟨R,hr,transfer⟩ := projectiveBoxInCoordinates I
  obtain ⟨M,hm,c,cp,high⟩ := Result.sharpHighSpace K k hk lk
  obtain ⟨N,hn,d,dp,low⟩ := Result.sharpBinarySpace K k hk lk
  let W := max R A
  have hw : 1 ≤ W := hr.trans (le_max_left ..)
  have wp := zero_lt_one.trans_le hw
  have hmn := hm.trans (le_max_left M N)
  refine ⟨max M N*W,one_le_mul_of_one_le_of_one_le hmn hw,(c+d)*W^((10:ℝ)-2),by positivity,?_⟩
  rintro F geo B two ⟨eff,cod,coeff,free,D,dim,sub,sing,height⟩
  have bp : 0 < B := by linarith
  have grow : B≤W*B := le_mul_of_one_le_left bp.le hw
  have cap : planeHeight D ≤ (W*B)^(price k) := by
    rw [Real.mul_rpow wp.le bp.le]
    apply height.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (le_max_right R A).trans ((Real.rpow_one W).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_le hw (by unfold price; split <;> norm_num)))
  rw [mul_assoc] at free
  have shrink (T : ℝ) (le : T ≤ max M N) : shortFree F (T*(W*B)) :=
    fun x hx ↦ free x ⟨hx.1,hx.2.1,fun i v ↦ (hx.2.2 i v).trans
      (mul_le_mul_of_nonneg_right le (by positivity))⟩
  have bound : CardBound (zeroBox F (W*B)) ((c+d)*(W*B)^((10:ℝ)-2)) := by
    by_cases reg : ∃ h ∈ D, 3 ≤ (hessian F h).rank
    · exact (high F D _ geo cod eff (two.trans grow) (coeff.trans grow)
        (shrink M (le_max_left ..)) dim sub sing cap reg).weaken
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right dp.le) (by positivity))
    push Not at reg
    exact (low F D _ geo cod eff (two.trans grow) (coeff.trans grow)
      (shrink N (le_max_right ..)) dim sub sing cap (fun h hh ↦ Nat.le_of_lt_succ (reg h hh))).weaken
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left cp.le) (by positivity))
  have box := bound.subset (S:=zeroBox F (R*B)) (fun _ hx ↦ ⟨⟨hx.1.1,fun i v ↦
    (hx.1.2 i v).trans (mul_le_mul_of_nonneg_right (le_max_left ..) bp.le)⟩,hx.2⟩)
  have pts := transfer F geo.1 B (by linarith)
  rw [show linearPullback I.toLinearMap F=F from MvPolynomial.funext fun x ↦ eval_linearPullback _ x F] at pts
  refine ⟨atHeight_finite _ _,(Nat.cast_le.mpr pts).trans (box.2.trans_eq ?_)⟩
  rw [Real.mul_rpow wp.le bp.le,mul_assoc,add_zero,Nat.cast_ofNat]

end DimensionGrowth.SharpKernel
