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

/-! If a cubic quotient is linear in one coordinate, the rectangular
divisibility estimate saves one side. Long kernel directions cost a
bounded factor even after the dilation to balanced representatives. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

theorem linearImageBox_by_fibres {K : Type} [Field K] [NumberField K] {n m : ℕ}
    (L : Vec K n →ₗ[K] Vec K m) (onto : Function.Surjective L)
    {S : Set (Vec K n)} {I : Set (Vec K m)} {R v h : ℝ} (box : S ⊆ integralBox K n R)
    (image : ∀ x ∈ S, L x ∈ I) (count : CardBound I v) (hn : 0 ≤ h)
    (fibre : ∀ z, CardBound (translateSet (LinearMap.ker L) z ∩ integralBox K n R) h) :
    CardBound S (v*h) := by
  classical
  let lift (y : Vec K m) := (onto y).choose
  let pts (y : I) := translateSet (LinearMap.ker L) (lift y.val) ∩ integralBox K n R
  apply cardBound_of_set_cover count S pts _ hn (fun y ↦ fibre _)
  intro x hx
  refine ⟨⟨L x,image x hx⟩,?_,box hx⟩
  change x - lift (L x) ∈ LinearMap.ker L
  rw [LinearMap.mem_ker,map_sub,show L (lift (L x)) = L x from (onto _).choose_spec,sub_self]

theorem quotientBox_by_fibres {K : Type} [Field K] [NumberField K] {n m : ℕ}
    (F : Poly K n) (G E : Poly K m) (L : Vec K n →ₗ[K] Vec K m) (onto : Function.Surjective L)
    (values : ∀ x, eval x F = eval (L x) G) {T : Vec ℝ m} {R u v h : ℝ}
    (image : L '' integralBox K n R ⊆ rectBox T)
    (cut : CardBound {x ∈ zeroBox F R | eval (L x) E = 0} u)
    (quotient : CardBound {y ∈ rectBox T | eval y G = 0 ∧ eval y E ≠ 0} v) (hn : 0 ≤ h)
    (fibre : ∀ z, CardBound (translateSet (LinearMap.ker L) z ∩ integralBox K n R) h) :
    CardBound (zeroBox F R) (u+v*h) := by
  classical
  let S := {x ∈ zeroBox F R | eval (L x) E ≠ 0}
  have good := linearImageBox_by_fibres L onto (S := S) (I := {y ∈ rectBox T | eval y G = 0 ∧ eval y E ≠ 0})
    (fun _ hx ↦ hx.1.1)
    (fun x hx ↦ ⟨image ⟨x,hx.1.1,rfl⟩,(values x).symm.trans hx.1.2,hx.2⟩) quotient hn fibre
  apply (cut.union good).subset
  intro x hx
  by_cases zero : eval (L x) E = 0
  · exact Or.inl ⟨hx,zero⟩
  · exact Or.inr ⟨hx,zero⟩

/-- The product bound concerns the original quotient box after omitting
the linear variable, and the minimum is measured on that same kernel. -/
def linearQuotientPolynomialBoxFamily {K : Type} [Field K] [NumberField K] (n a t m : ℕ) (D E : ℝ)
    (widthPower : ℕ) : Family K n :=
  fun F B ↦ ∃ (G : Poly K (m+1)) (L : Vec K n →ₗ[K] Vec K (m+1)) (p : Fin (m+1)) (T : Vec ℝ (m+1)),
    Function.Surjective L ∧ (∀ x, eval x F = eval (L x) G) ∧ G.degreeOf p = 1 ∧
    finrank K (LinearMap.ker L) = a+t ∧ B ≤ relMinimum (LinearMap.ker L) (a+1) ∧
    L '' integralBox K n B ⊆ rectBox T ∧ (∀ i, B ≤ T i ∧ T i ≤ D*B^widthPower) ∧
    (∏ j ∈ Finset.univ.erase p, T j) ≤ E*B^(m+t)

/-- The open fibres and the proper intersection together give the
projective dimension-growth exponent n-2, uniformly in the quotient map. -/
theorem linearQuotientPolynomialBox_count (boxes : Claim.boxesAndGrid) (lattice : Claim.latticeMinima)
    (lin : Claim.resultantCount) (K : Type) [Field K] [NumberField K] (n a t m : ℕ)
    (hm : 1 ≤ m) (size : n = a+t+(m+1)) (D E : ℝ) (hE : 0 < E) (widthPower : ℕ) :
    withEpsilon K n (linearQuotientPolynomialBoxFamily n a t m D E widthPower) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  intro η hη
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
  have prod : (∏ j ∈ Finset.univ.erase p, W j) ≤ (U^m*E)*B^(m+t) := by
    simp only [W,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ p),
      Finset.card_univ,Fintype.card_fin,Nat.add_sub_cancel]
    exact (mul_le_mul_of_nonneg_left volume (pow_nonneg up.le _)).trans_eq (mul_assoc ..).symm
  have image := dilate (m+1) L T B M bo hM (fun i ↦ bp.le.trans (sides i).1) box
  obtain ⟨Q,dQ,proper,openPts⟩ := openCount G p W B (surjectiveQuotient_geoForm L onto geo values) linear hB wide
  have cut := intersection _ L F G Q onto values geo dQ proper (M*B) (one_le_mul_of_one_le_of_one_le hM bo)
  have raw := quotientBox_by_fibres F G Q L onto values image cut openPts (by positivity : 0 ≤ V*M^(a+t)*B^a)
    (fun z ↦ fibres _ a t rank z M B hM bo long)
  have closedBound : N*(M*B)^d ≤ N*M^d*B^(d+η) := by
    rw [Real.mul_rpow mp.le bp.le,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le bo (by linarith : d ≤ d+η)) (by positivity)
  have openBound : (C*B^(η-1)*(∏ j ∈ Finset.univ.erase p, W j))*(V*M^(a+t)*B^a) ≤ P*B^(d+η) := by
    calc
      _ ≤ (C*B^(η-1)*((U^m*E)*B^(m+t)))*(V*M^(a+t)*B^a) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left prod (by positivity)) (by positivity)
      _ = P*(B^(η-1)*B^(m+t)*B^a) := by dsimp [P]; ring
      _ = _ := by
        rw [← Real.rpow_natCast B (m+t),← Real.rpow_natCast B a,← Real.rpow_add bp,← Real.rpow_add bp]
        congr 2
        dsimp [d]; rw [size]; push_cast; ring
  have idForm : linearPullback idCoord.toLinearMap F = F := MvPolynomial.funext fun x ↦ eval_linearPullback _ x F
  have proj := transfer F geo.1 B bo
  rw [idForm] at proj
  exact ⟨atHeight_finite _ _,(Nat.cast_le.mpr proj).trans (raw.2.trans
    ((add_le_add closedBound openBound).trans_eq (add_mul ..).symm))⟩

abbrev linearQuotientBoxFamily {K : Type} [Field K] [NumberField K] (n a t m : ℕ) (D E : ℝ) : Family K n :=
  linearQuotientPolynomialBoxFamily n a t m D E 2

theorem linearQuotientBox_count (boxes : Claim.boxesAndGrid) (lattice : Claim.latticeMinima)
    (lin : Claim.resultantCount) (K : Type) [Field K] [NumberField K] (n a t m : ℕ)
    (hm : 1 ≤ m) (size : n = a+t+(m+1)) (D E : ℝ) (hE : 0 < E) :
    withEpsilon K n (linearQuotientBoxFamily n a t m D E) :=
  linearQuotientPolynomialBox_count boxes lattice lin K n a t m hm size D E hE 2

end DimensionGrowth
