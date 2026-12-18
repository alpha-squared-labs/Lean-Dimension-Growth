/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Threefolds.ThreefoldBaseWeights
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.LinearCubicBoxCount
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.QuotientBoxIntersection
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.QuotientImageWidths
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.QuotientConeCounts
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Surfaces.AffineSliceCounts
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicHeights
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections
import Mathlib.Algebra.MvPolynomial.Funext

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.LinearQuotientCount
import Mathlib.Tactic

/-! Absorb the resultant estimate's loss in the product of the
remaining widths. Adapted from LinearQuotientCount. -/
@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.SharpQuotient

def linearFamily {K : Type} [Field K] [NumberField K] (n a t m : ℕ) (D E : ℝ)
    (widthPower : ℕ) (η : ℝ) : Family K n :=
  fun F B ↦ ∃ (G : Poly K (m+1)) (L : Vec K n →ₗ[K] Vec K (m+1)) (p : Fin (m+1)) (T : Vec ℝ (m+1)),
    Function.Surjective L ∧ (∀ x, eval x F = eval (L x) G) ∧ G.degreeOf p = 1 ∧
    finrank K (LinearMap.ker L) = a+t ∧ B ≤ relMinimum (LinearMap.ker L) (a+1) ∧
    L '' integralBox K n B ⊆ rectBox T ∧ (∀ i, B ≤ T i ∧ T i ≤ D*B^widthPower) ∧
    (∏ j ∈ Finset.univ.erase p, T j) ≤ E*B^((m:ℝ)+t-η)

/-- The open fibres and the proper intersection together give the
projective dimension-growth exponent n-2, uniformly in the quotient map. -/
theorem linearCountSaved (boxes : Claim.boxesAndGrid) (lattice : Claim.latticeMinima)
    (lin : Claim.resultantCount) (K : Type) [Field K] [NumberField K] (n a t m : ℕ)
    (hm : 1 ≤ m) (size : n = a+t+(m+1)) (D E : ℝ) (hE : 0 < E) (widthPower : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ C > (0:ℝ), ∀ F : Poly K n, geoForm 3 F → ∀ B ≥ (2:ℝ),
    linearFamily n a t m D E widthPower η F B →
    CardBound (atHeight (hypersurface F) B) (C*B^((n:ℝ)-2)) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let idCoord := LinearEquiv.refl K (Vec K n)
  obtain ⟨M,hM,transfer⟩ := projectiveBoxInCoordinates idCoord
  obtain ⟨A,hA,dilate⟩ := dilatedLinearImageBox K n
  let U := A*M
  have hu : 1 ≤ U := one_le_mul_of_one_le_of_one_le hA hM
  have up := zero_lt_one.trans_le hu
  have mp := zero_lt_one.trans_le hM
  obtain ⟨J,hJ,cap⟩ := constant_times_power_bound (U*D) widthPower
  obtain ⟨C,hC,openCount⟩ := linearCoordinateBoxOffIntersection lin K m hm J η hJ hη
  obtain ⟨N,hN,intersection⟩ := quotientIntersectionBox boxes K n
  obtain ⟨V,hV,fibres⟩ := longVertexFibreBounds lattice K n
  let d := (n:ℝ)-2
  let P := C*(U^m*E)*(V*M^(a+t))
  have cp := zero_lt_one.trans_le hC
  have vp := zero_lt_one.trans_le hV
  have pp : 0 < P := by dsimp [P]; positivity
  refine ⟨N*M^d+P,by positivity,?_⟩
  rintro F geo B hB ⟨G,L,p,T,onto,values,linear,rank,long,box,sides,volume⟩
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  let W (i : Fin (m+1)) := U*T i
  have wide (i) : B ≤ W i ∧ W i ≤ B^J := by
    refine ⟨(sides i).1.trans (le_mul_of_one_le_left (bp.le.trans (sides i).1) hu),?_⟩
    calc
      _ ≤ U*(D*B^widthPower) := mul_le_mul_of_nonneg_left (sides i).2 up.le
      _ ≤ _ := by simpa [mul_assoc] using cap B hB
  have prod : (∏ j ∈ Finset.univ.erase p, W j) ≤ (U^m*E)*B^((m:ℝ)+t-η) := by
    simp only [W,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ p),
      Finset.card_univ,Fintype.card_fin,Nat.add_sub_cancel]
    exact (mul_le_mul_of_nonneg_left volume (pow_nonneg up.le _)).trans_eq (mul_assoc ..).symm
  have image := dilate (m+1) L T B M bo hM (fun i ↦ bp.le.trans (sides i).1) box
  obtain ⟨Q,dQ,proper,openPts⟩ := openCount G p W B (surjectiveQuotient_geoForm L onto geo values) linear hB wide
  have cut := intersection _ L F G Q onto values geo dQ proper (M*B) (one_le_mul_of_one_le_of_one_le hM bo)
  have raw := quotientBox_by_fibres F G Q L onto values image cut openPts (by positivity : 0 ≤ V*M^(a+t)*B^a)
    (fun z ↦ fibres _ a t rank z M B hM bo long)
  have closedBound : N*(M*B)^d ≤ N*M^d*B^d := by
    rw [Real.mul_rpow mp.le bp.le,← mul_assoc]
  have openBound : (C*B^(η-1)*(∏ j ∈ Finset.univ.erase p, W j))*(V*M^(a+t)*B^a) ≤ P*B^d := by
    calc
      _ ≤ (C*B^(η-1)*((U^m*E)*B^((m:ℝ)+t-η)))*(V*M^(a+t)*B^a) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left prod (by positivity)) (by positivity)
      _ = P*(B^(η-1)*B^((m:ℝ)+t-η)*B^a) := by dsimp [P]; ring
      _ = _ := by
        rw [← Real.rpow_natCast B a,← Real.rpow_add bp,← Real.rpow_add bp]
        congr 2
        dsimp [d]; rw [size]; push_cast; ring
  have idForm : linearPullback idCoord.toLinearMap F = F := MvPolynomial.funext fun x ↦ eval_linearPullback _ x F
  have proj := transfer F geo.1 B bo
  rw [idForm] at proj
  exact ⟨atHeight_finite _ _,(Nat.cast_le.mpr proj).trans (raw.2.trans
    ((add_le_add closedBound openBound).trans_eq (add_mul ..).symm))⟩

end DimensionGrowth.SharpQuotient
