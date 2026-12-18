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
public import DimensionGrowth.Sharp.BinaryImage
public import DimensionGrowth.Sharp.LowSection
public import DimensionGrowth.Sharp.CubicFiveRadical
public import DimensionGrowth.Sharp.Neighbours
public import DimensionGrowth.Sharp.PencilCuts
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalDifferences
import Mathlib.Tactic

/-! Exact endpoint. Adapted from LowPolarSingularSpaceCount. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.SharpKernel


def price (k : ℕ) : ℝ := if k = 4 then 17/10 else 13/10

theorem properD {K : Type} [Field K] {D : Submodule K (Vec K 10)} (small : finrank K D ≤ 6) :
    D ≠ ⊤ := by
  rintro rfl
  simp [Vec] at small

end DimensionGrowth.SharpKernel

namespace DimensionGrowth
open SharpKernel SharpNear

def Claim.sharpBinarySpace : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (k : ℕ), 4 ≤ k → k ≤ 6 →
    ∃ M ≥ (1:ℝ), ∃ C > (0:ℝ), ∀ (F : Poly K 10) (D : Submodule K (Vec K 10)) (B:ℝ),
      geoForm 3 F → singularCodim F 3 → effective F=8 → 2≤B → coeffHeight F ≤ B →
      shortFree F (M*B) → finrank K D=k → kernelSpace F ≤ D → (D:Set _) ⊆ singularCone F →
      planeHeight D ≤ B^(price k) → (∀ h∈D,(hessian F h).rank ≤ 2) →
      CardBound (zeroBox F B) (C*B^((10:ℝ)-2))

theorem Result.sharpBinarySpace : Claim.sharpBinarySpace := by
  classical
  intro K _ _ k hk lk
  obtain ⟨c,cu,choose⟩ := lowPolarSpace_shortBinaryNormals K 10 k (by decide) (by omega)
  let E := max c 4
  have eu : 1 ≤ E := cu.trans (le_max_left ..)
  obtain ⟨s,hs,sectionBound⟩ := sectionCount K 10 (by decide)
  obtain ⟨b,hb,classes⟩ := binaryImage K 10 (by decide) E (1/400) eu (by norm_num)
  obtain ⟨q,hq,img⟩ := smallRadical_quotientClasses K 10 (10-k)
  obtain ⟨a,ha,near⟩ := sharpNeighbours K 10 1 (max q b) (hb.trans_le (le_max_right ..))
  refine ⟨1,le_rfl,max s a,hs.trans_le (le_max_left ..),?_⟩
  intro F D B geo cod _ two coeff free dim _ sing ht low
  rw [one_mul] at free
  have one : 1≤B := by linarith
  have bp := zero_lt_one.trans_le one
  have cap : price k ≤ 17/10 := by unfold price; split <;> norm_num
  have scale := Real.rpow_nonneg bp.le ((10:ℝ)-2)
  by_cases inv : ∃ H, invariantSection F H D
  · obtain ⟨H,h⟩ := inv
    have small : price k ≤ (finrank K D:ℝ)/2-slack := by
      rw [dim]; unfold slack; linarith [show (4:ℝ) ≤ k by exact_mod_cast hk]
    exact (sectionBound F H D B geo (notOne cod) two coeff free h (by omega)
      (ht.trans (Real.rpow_le_rpow_of_exponent_le one small))
      (fun x u v hu hv ↦ singularSubspace_secondDifference geo.1 sing x u v hu hv)).weaken
      (mul_le_mul_of_nonneg_right (le_max_left ..) scale)
  have high : ∃ h ∈ D, 2 ≤ (hessian F h).rank := by
    by_contra! tiny
    exact inv (rankOneSection geo.1 D (properD (dim.le.trans lk)) sing fun h hh ↦ Nat.le_of_lt_succ (tiny h hh))
  obtain ⟨T,v,w,td,rad,ker,vh,wh⟩ := (choose F D geo.1 sing dim low high).resolve_left inv
  have cost : c*coeffHeight F*planeHeight D ≤ E*B^E := calc
    _ ≤ c*B*B^(price k) := mul_le_mul (mul_le_mul_of_nonneg_left coeff (zero_le_one.trans cu)) ht
      (Height.mulHeight_pos _).le (mul_nonneg (zero_le_one.trans cu) bp.le)
    _ = c*B^(price k+1) := by rw [Real.rpow_add_one bp.ne'];ring
    _ ≤ _ := mul_le_mul (le_max_left ..)
      (Real.rpow_le_rpow_of_exponent_le one (le_trans (by linarith : price k+1 ≤ 4) (le_max_right ..)))
      (by positivity) (zero_le_one.trans eu)
  have fh : coeffHeight F ≤ E*B^E := coeff.trans <| calc
    B ≤ B^E := (Real.rpow_one B).symm.le.trans (Real.rpow_le_rpow_of_exponent_le one eu)
    _ ≤ _ := le_mul_of_one_le_left (by positivity) eu
  have gap : (finrank K D:ℝ)*(1/200) < 1/5 := by
    rw [dim]; linarith [show (k:ℝ) ≤ 6 by exact_mod_cast lk]
  have proj := (img D B (by omega) one).subset
    (Set.image_mono (show zeroBox F B ⊆ integralBox K 10 B from fun _ h ↦ h.1))
  have cheapImg : CardBound (D.mkQ '' zeroBox F B) (max q b*B^((10:ℝ)-2-1/5)) := by
    apply proj.weaken
    have ex : price k+((10-k:ℕ):ℝ) ≤ 10-2-1/5 := by interval_cases k <;> norm_num [price]
    calc
      _ ≤ q*B^(price k)*B^(10-k) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ht hq.le) (by positivity)
      _ = q*B^(price k+((10-k:ℕ):ℝ)) := by rw [Real.rpow_add bp,Real.rpow_natCast,mul_assoc]
      _ ≤ _ := mul_le_mul (le_max_left ..) (Real.rpow_le_rpow_of_exponent_le one ex)
        (by positivity) (hq.le.trans (le_max_left ..))
  let r := B^(1-1/200:ℝ)
  have hr : 1 ≤ r := Real.one_le_rpow one (by norm_num)
  have le : r ≤ B := by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one (by norm_num : (1:ℝ)-1/200 ≤ 1)
  have outside : ∀ h ∈ D, h ∈ integralBox K 10 r → h ≠ 0 → h ∉ vertex F :=
    fun h _ hw ne hv ↦ ne (free h ⟨hv,hw.1,fun i z ↦ (hw.2 i z).trans le⟩)
  apply CardBound.weaken _ (mul_le_mul_of_nonneg_right (le_max_right s a) scale)
  apply near F (zeroBox F B) B (1/5) (1/200) (1/400) D (fun _ ↦ D) geo one Set.Subset.rfl
    (by norm_num) (by norm_num) (by norm_num) gap sing (fun _ ↦ le_rfl) cheapImg outside
    (fun _ _ _ _ _ hd _ ↦ ⟨0,hd⟩)
  intro i h hd hw ne
  have bound := classes F T D v w h B geo cod two fh ker td (vh.trans cost) (wh.trans cost)
    rad hd (outside h hd hw ne) r hr le hw
  refine (bound.subset (Set.image_mono ?_)).weaken ?_
  · rintro x ⟨hx,hy⟩
    refine ⟨hx,?_⟩
    have hs : x+h-x ∈ singularCone F := by simpa only [add_sub_cancel_left] using sing hd
    simpa only [add_sub_cancel_left] using smallRadical_actualPolar geo.1 hy.2 hx.2 hs
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (mul_nonneg (Height.mulHeight_pos _).le
      (Real.rpow_nonneg bp.le _))

end DimensionGrowth
