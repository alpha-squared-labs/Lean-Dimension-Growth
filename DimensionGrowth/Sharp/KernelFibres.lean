/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveDifferenceClasses
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.IndependentSmallCubicBases
import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.IndependentStrongCutoff
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.DimensionGrowthOfShortFreeCubics
import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.InvariantRankZeroExceptions
import Mathlib.Algebra.MvPolynomial.Funext

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FiveOutputs.PlaneConicFiveKernelCount
public import DimensionGrowth.Sharp.RegularClusters
public import DimensionGrowth.Sharp.LowClusters
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.InvariantRankZeroExceptions
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalDifferences
import Mathlib.Tactic

/-! Exact endpoint. Adapted from PlaneConicFiveKernelCount. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.SharpKernel


open SharpNear

theorem payment {B A c d ρ : ℝ} {j n : ℕ} (hj : j ≤ n) (hb : 1 ≤ B)
    (ha : 0 < A) (hc : 0 < c) (hd : 0 < d) (hρ : 0 < ρ) (room : n*ρ ≤ slack) :
    (c*(A*B^(((n:ℝ)-6)/2-2*slack))*B^4)*((B/B^(1-ρ))^j) *
      (d*B^(((n:ℝ)-6)/2+slack)) ≤ c*A*d*B^((n:ℝ)-2) := by
  have bp := zero_lt_one.trans_le hb
  have ratio : B/B^(1-ρ) = B^ρ := by
    calc
      _ = B^(1:ℝ)/B^(1-ρ) := by rw [Real.rpow_one]
      _ = _ := by rw [←Real.rpow_sub bp]; ring_nf
  have gap := (mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ n by exact_mod_cast hj) hρ.le).trans room
  rw [ratio,←Real.rpow_mul_natCast bp.le,←Real.rpow_natCast B 4]
  calc
    _ = c*A*d*(B^(((n:ℝ)-6)/2-2*slack)*B^((4:ℕ):ℝ)*B^(ρ*(j:ℝ))*B^(((n:ℝ)-6)/2+slack)) := by ring
    _ ≤ _ := by
      rw [←Real.rpow_add bp,←Real.rpow_add bp,←Real.rpow_add bp]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow_of_exponent_le hb (by push_cast; rw [mul_comm ρ]; unfold slack at *; linarith only [gap])

end DimensionGrowth.SharpKernel
namespace DimensionGrowth
open SharpKernel SharpNear

def Claim.sharpKernelFibres : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 10 ≤ n → ∀ A ≥ (1:ℝ),
    ∃ M ≥ (1:ℝ), ∃ C > (0:ℝ), ∀ (F : Poly K n) (D H : Submodule K (Vec K n)) (B : ℝ),
      geoForm 3 F → ¬singularCodim F 1 → 2 ≤ B → coeffHeight F ≤ B → shortFree F (M*B) →
      SingularKernelFibres F D H 4 → planeHeight D ≤ A*B^(((n:ℝ)-6)/2-2*slack) →
      CardBound (zeroBox F B) (C*B^((n:ℝ)-2))

theorem Result.sharpKernelFibres : Claim.sharpKernelFibres := by
  classical
  intro K _ _ n hn A hA
  have ten : (10:ℝ) ≤ n := by exact_mod_cast hn
  have np : 0 < (n:ℝ) := by linarith
  let ρ := slack/(2*n)
  have hρ : 0 < ρ := by unfold ρ slack; positivity
  have tiny : ρ ≤ 1 := (div_le_iff₀ (by positivity : (0:ℝ)<2*n)).mpr (by unfold slack; linarith)
  have room : n*ρ ≤ slack := by
    have : (n:ℝ)*ρ=slack/2 := by unfold ρ; field_simp
    rw [this]; norm_num [slack]
  obtain ⟨M,hM,a,ha,reg⟩ := sharpPolarClusters K n ρ hρ tiny
  obtain ⟨b,hb,sectionBound⟩ := sectionCount K n (by omega)
  obtain ⟨c,hc,classes⟩ := smallRadical_quotientClasses K n 4
  obtain ⟨d,hd,localCount⟩ := lowCount K n hn
  obtain ⟨e,he,hyp⟩ := cubicHyperplane_zeroBox K n
  obtain ⟨f,hf,pol⟩ := polarCount K n
  have ap := zero_lt_one.trans_le hA
  have pc := packPos K n
  let L := c*A*d*packConst K n
  have lp : 0 < L := by dsimp [L]; positivity
  refine ⟨M,hM,max b ((e+f)+(a+L)),hb.trans_le (le_max_left ..),?_⟩
  intro F D H B geo normal two coeff free geom height
  have one : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le one
  have shrink {r : ℝ} (le : r ≤ M*B) : shortFree F r :=
    fun x hx ↦ free x ⟨hx.1,hx.2.1,fun i v ↦ (hx.2.2 i v).trans le⟩
  by_cases some : cheap F D B
  · obtain ⟨G,E,sub,inv,rank,small⟩ := some
    have total := sectionBound F G E B geo normal two coeff
      (shrink (le_mul_of_one_le_left bp.le hM)) inv rank small
      (fun x u v hu hv ↦ singularSubspace_secondDifference geo.1 geom.singular x u v (sub hu) (sub hv))
    exact total.weaken (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  let R := B^(1-ρ)
  have hr : 1 ≤ R := Real.one_le_rpow one (by linarith)
  have le : R ≤ B := by simpa using (Real.rpow_le_rpow_of_exponent_le one (by linarith : 1-ρ ≤ (1:ℝ)))
  let U := integralBoxSpan D (M*R)
  have outside := hyp F H B geo geom.hyperplaneDim one
  have out := pol F D B (M*R) geo one (fun h _ w nz hv ↦
    nz (shrink (mul_le_mul_of_nonneg_left le (by linarith : 0 ≤ M)) h ⟨hv,w⟩))
  let S := {x ∈ zeroBox F B | x ∉ H ∧ x ∉ exceptional F U B}
  have box : S ⊆ zeroBox F B := fun _ h ↦ h.1
  have inside : S ⊆ integralBox K n B := fun _ h ↦ (box h).1
  have fin : S.Finite := (translatedBox_minima (⊤ : Submodule K (Vec K n)) 0 B one).1.subset
    fun _ h ↦ ⟨show _ ∈ (⊤ : Submodule K (Vec K n)) from Submodule.mem_top,inside h⟩
  obtain ⟨T,ts,sep,cover⟩ := centres D S R fin
  have regular := reg F D S T B geo.1 geom.singular two box ts sep (fun _ h ↦ h.2.2)
  let Q := {p ∈ T | ¬regularAt F D S R p}
  have sub : Q ⊆ S := fun _ h ↦ ts h.1
  have full : thin D (finrank K D) S := fun _ _ ↦ ⟨D,le_rfl,fun _ _ h ↦ h⟩
  have num := countByImage (zero_lt_one.trans_le hr) le inside full le_rfl sub
    (fun x hx y hy ↦ sep x hx.1 y hy.1)
    ((classes D B geom.kernelDim one).subset (Set.image_mono (sub.trans inside)))
  let W := {x | ∃ p ∈ Q, x ∈ group D S R p}
  have low : CardBound W (L*B^((n:ℝ)-2)) := by
    have pay := payment (D.finrank_le.trans_eq (finrank_fin_fun K)) one ap hc hd hρ room
    have price := localCount F D H S B R geom one hr box (fun _ h ↦ h.2.1) some
    apply (cardBound_of_set_cover num W (fun p : Q ↦ group D S R p.val)
      (by rintro x ⟨p,hp,hx⟩; exact ⟨⟨p,hp⟩,hx⟩) (by positivity)
      (fun p ↦ price p (sub p.property) p.property.2)).weaken
    have gain := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left height hc.le) (by positivity : 0 ≤ B^(4:ℕ)))
      (by positivity : 0 ≤ packConst K n*(B/R)^finrank K D)
    apply (mul_le_mul_of_nonneg_right gain (by positivity)).trans
    unfold L R
    convert mul_le_mul_of_nonneg_right pay pc.le using 1 <;> ring
  have total := (outside.union out).union (regular.union low)
  apply (total.subset ?_).weaken
  · rw [←add_mul,←add_mul,←add_mul]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
  intro x hx
  by_cases onH : x ∈ H
  · exact Or.inl (Or.inl ⟨hx,onH⟩)
  by_cases bad : x ∈ exceptional F U B
  · exact Or.inl (Or.inr bad)
  have xs : x ∈ S := ⟨hx,onH,bad⟩
  obtain ⟨p,pt,mem⟩ : ∃ p ∈ T, x ∈ group D S R p := by
    by_cases xt : x ∈ T
    · exact ⟨x,xt,centreMem hr D xs⟩
    obtain ⟨p,pt,hit⟩ := cover x xs xt
    exact ⟨p,pt,xs,hit⟩
  by_cases good : regularAt F D S R p
  · exact Or.inr (Or.inl ⟨p,pt,good,mem⟩)
  exact Or.inr (Or.inr ⟨p,⟨pt,good⟩,mem⟩)

end DimensionGrowth
