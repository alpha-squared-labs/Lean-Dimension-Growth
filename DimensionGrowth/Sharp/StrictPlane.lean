/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.NormalForms.InvariantRankZero
public import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.InvariantSmoothFibreCount
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Radicals.InvariantVertexFibres

public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.TwoShortDirections
public import DimensionGrowth.Sharp.StrictTrace
public import DimensionGrowth.Sharp.StrictBinary
public import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.ScalarHeights
public import DimensionGrowth.Proofs.Arithmetic.Divisibility.FlagDivisibility
public import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.IndependentSmallCubicBases
import Mathlib.Tactic

/-! Exact endpoint. Adapted from TwoShortDirections. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth
open SharpPlane

def Claim.sharpTwoPlane : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (A η : ℝ), 1 ≤ A → 0 < η → η ≤ 1/100 → 3 ≤ n →
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly K n) (H E D : Submodule K (Vec K n)) (B : ℝ),
      geoForm 3 F → ¬ singularCodim F 1 → 2 ≤ B → coeffHeight F ≤ A*B^A →
      invariantSection F H E → shortFree F B →
      D ≤ E → Module.finrank K D = 2 →
      let p := relMinimum D 1; let q := relMinimum D 2
      p*q ≤ A*B^(1-6*η) → Real.sqrt p*q ≤ A*B^(1/2-η) →
      CardBound (zeroBox F B) (C*B^((n : ℝ)-2))

theorem Result.sharpTwoPlane : Claim.sharpTwoPlane := by
  classical
  intro K _ _ n A η hA hη tiny hn
  obtain ⟨e,pe,frames⟩ := invariantBinary_smoothFibreCount_of_curves curveCountingInput_proved latticeMinima K n A (η/2) (by positivity)
  obtain ⟨s,ps,smooth⟩ := sqrtFibres latticeMinima divisibilityOnFlag K n hn A η e hA hη pe
  let R := 2*(2:ℝ)^(n*finrank ℚ K)
  have rp : 0 < R := by dsimp [R]; positivity
  obtain ⟨v,pv,vertexLines⟩ := smallFibres latticeMinima divisibilityOnFlag K n hn A η R hA hη rp
  obtain ⟨c,pc,zeroBlock⟩ := strict_rankZero latticeMinima divisibilityOnFlag K n hn A η hA hη tiny
  obtain ⟨h,ph,cutH⟩ := cubicHyperplane_zeroBox K n
  obtain ⟨g,pg,cutQ⟩ := cubicQuadric_zeroBox K n
  let C := c+v+s+h+g
  have cp : 0 < C := by dsimp [C]; positivity
  refine ⟨C,cp,?_⟩
  intro F H E D B cubic normal big coeff inv free sub rank p q strict short
  have unit : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le unit
  have ap := zero_le_one.trans hA
  have prod : p*q ≤ A*B := strict.trans (mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_exponent_le unit (show 1-6*η ≤ 1 by linarith)).trans_eq (Real.rpow_one B)) ap)
  have width : q ≤ A*B := (le_mul_of_one_le_left (zero_le_one.trans (relMinimum_one_le D (by decide) rank.ge))
    (relMinimum_one_le D le_rfl (by omega))).trans prod
  let P := B^((n:ℝ)-2)
  have nP : 0 ≤ P := Real.rpow_nonneg bp.le _
  have powers : B^((n:ℝ)-2) ≤ P := le_rfl
  obtain ⟨a,na,ker,_⟩ := hyperplane_normal_height H inv.1
  obtain ⟨original,eq⟩ := invariantSection_polarFactorMap cubic.1 inv a na ker
  let L := original.comp (Submodule.inclusion sub)
  have factor (u : D) : polar F u = linForm a*linForm (L u) := eq (Submodule.inclusion sub u)
  have onD (u : D) : a ⬝ᵥ (u:Vec K n) = 0 := show (u:Vec K n) ∈ LinearMap.ker (dotProductEquiv K _ a) from
    ker ▸ (sub.trans inv.2.1) u.property
  have off {x : Vec K n} (hx : x ∉ H) : a ⬝ᵥ x ≠ 0 := fun z ↦ hx
    (ker ▸ (show x ∈ LinearMap.ker (dotProductEquiv K _ a) from z))
  obtain ⟨b,fibre⟩ := frames D rank
  let Q := invariantBinaryLevelQuadric L (b 0) (b 1)
  have withinH := (cutH F H B cubic inv.1 unit).weaken (mul_le_mul_of_nonneg_left powers ph.le)
  by_cases zero : Q = 0
  · rcases invariantBinary_zeroLevel_cases D b L (invariantPolar_symmetric F D a L na onD factor) zero with
      radical | ⟨u,nu,prop⟩
    · exact (zeroBlock F H E D a L B cubic normal big coeff inv free sub rank prod width strict ker factor radical).weaken
        (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith : c ≤ C) nP)
    let S := {x | x ∉ H ∧ x ∈ zeroBox F B}
    have main : CardBound S (v*P) := by
      apply vertexLines F H E D B S cubic big coeff inv free sub rank prod (strict.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le unit (by linarith)) ap)) Set.Subset.rfl
      intro x hx
      have bound := invariantBinary_vertexFibreCount F D a L u x B bp.le free hx.2 (off hx.1) onD factor nu prop
      exact (bound.subset (S := {z ∈ S | D.mkQ z = D.mkQ x}) (fun z hz ↦ ⟨hz.1.2,hz.2⟩)).weaken
        (le_mul_of_one_le_right rp.le (Real.one_le_rpow unit (by positivity)))
    have all := (withinH.union main).subset (S := zeroBox F B) (fun x hx ↦ by
      by_cases inH : x ∈ H
      · exact Or.inl ⟨hx,inH⟩
      · exact Or.inr ⟨inH,hx⟩)
    apply all.weaken
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) nP
  · let S := {x | (x ∉ H ∧ x ∈ zeroBox F B) ∧ eval x Q ≠ 0}
    have pq : p ≤ q := relMinimum_mono D (by decide) (by omega)
    have main : CardBound S (s*P) := by
      apply smooth F H E D B S cubic big coeff inv free sub rank prod short (fun _ hx ↦ hx.1)
      intro x hx
      have bound := fibre F a L x B big (pq.trans width) na onD factor hx.1.2 (off hx.1.1) hx.2
      exact bound.subset (fun z hz ↦ ⟨hz.1.1.2,hz.2⟩)
    have withinQ := (cutQ F Q B cubic (invariantBinaryLevelQuadric_homogeneous L (b 0) (b 1)) zero unit).weaken
      (mul_le_mul_of_nonneg_left powers pg.le)
    have all := ((withinH.union withinQ).union main).subset (S := zeroBox F B) (by
      intro x hx
      by_cases inH : x ∈ H
      · exact Or.inl (Or.inl ⟨hx,inH⟩)
      by_cases inQ : eval x Q = 0
      · exact Or.inl (Or.inr ⟨hx,inQ⟩)
      exact Or.inr ⟨⟨inH,hx⟩,inQ⟩)
    apply all.weaken
    rw [← add_mul,← add_mul]
    exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) nP

end DimensionGrowth
