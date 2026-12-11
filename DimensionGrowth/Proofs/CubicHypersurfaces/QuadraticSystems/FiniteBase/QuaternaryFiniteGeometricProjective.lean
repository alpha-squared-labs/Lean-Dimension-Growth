/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.QuaternaryFiniteFourierSupport
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.QuaternaryFiniteGeometricPrimeBox
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseRemainingCounts
import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.GeometricConstructiblePhaseRank
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineShortFreeCount
import DimensionGrowth.Proofs.Arithmetic.GoodReduction.ShiftGoodPrimePool
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.ShiftVertexReduction
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagShiftPrime
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Finite projective base and generic output map in `Claim.finiteFourNormalBase`. The original
number-field equation supplies a single specialization certificate for both
primes. The free plane and the quadratic outputs need only exist geometrically. -/

public noncomputable section
open Module MvPolynomial NumberField Filter
open scoped Classical
namespace DimensionGrowth
open EllipticArtinSchreier

section
variable (good : Claim.goodReduction) (budget : Claim.arithmeticDisplacementBudget)
  (difference : Claim.twoPrimeDifference) (gauss : Claim.quadraticAndScalarSums)
  (base : EtaleData) (ι : Coeff →+* ℂ) (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι))
  (fourier : Claim.fourierSupport (base.withGeometricRanks ι))
include good budget difference gauss base ι orth fourier

/-- Uniform original integral boxes, with the diagonal paid by effective
dimension at six or more outputs, or by the small coefficients and short-free
condition on the original cubic in ten or more coordinates. -/
theorem quaternaryFinite_geometricIntegralBox (K : Type) [Field K] [NumberField K] (f n : ℕ)
    (lo : 4≤f) (hi : f≤10) (fit : f+4≤n) (A D : ℝ) (oneA : 1≤A) (oneD : 1≤D) :
    ∃ c > (0:ℝ), ∃ R ≥ (1:ℝ), ∃ B₀,∀ B≥B₀,∀ F : Poly (𝓞 K) n,F.IsHomogeneous 3 →
      (∀ i,integralWidth (F.coeff i:K) (B^A)) → let G := map (algebraMap (𝓞 K) K) F
      geoForm 3 G → geomNormal G 4 f finiteBaseGeneric →
      (6≤f ∨ (10≤n ∧ largeCoefficients G (D*B^(19/25:ℝ)) ∧ shortFree G (R*B))) →
      CardBound (zeroBox G B) (c*B^((n:ℝ)-2)) := by
  have top := quaternaryFinite_topRankSupport _ fourier (geometricRanks_fibre base ι) f
  obtain ⟨p,c,cp,R,ro,B₁,box⟩ := quaternaryFinite_geometricPrimeBox budget difference gauss base ι orth K f n top lo hi fit
  obtain ⟨B₂,nonvertex⟩ := scaledShiftPool_nonvertex K n D R oneD ro
  obtain ⟨d,cert⟩ := normalPresentation_outputCertificate K n 4 f _ (quaternaryFinite_genericOutputTests f)
  let H := max 1 (A*d)
  obtain ⟨_,B₃,choose⟩ := good.2 K 0 H (4/5) (le_max_left ..) (by norm_num)
  obtain ⟨B₄,threshold⟩ := eventually_atTop.mp <|
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/5)).eventually_gt_atTop (2:ℝ)).and
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<6/5)).eventually_gt_atTop ((p:ℝ)^finrank ℚ K))
  refine ⟨c,cp,R,ro,max (max 2 B₁) (max B₂ (max B₃ B₄)),?_⟩
  rintro B high F hom width G geo ⟨M,model,member⟩ vertices
  obtain ⟨early,late⟩ := max_le_iff.mp high
  obtain ⟨two,t₁⟩ := max_le_iff.mp early
  obtain ⟨t₂,later⟩ := max_le_iff.mp late
  obtain ⟨t₃,t₄⟩ := max_le_iff.mp later
  have one : 1≤B := by linarith
  have bp := zero_lt_one.trans_le one
  obtain ⟨sep,large⟩ := threshold B t₄
  have wide : 2≤B^A := two.trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one oneA)
  obtain ⟨z,nz,sz,keep⟩ := cert F (B^A) wide hom width geo M model
  let S : Finset (𝓞 K) := {z}
  have card : (S.card:ℝ)≤H := by simpa only [S,Finset.card_singleton,Nat.cast_one] using le_max_left 1 (A*d)
  have size (u) (h : u∈S) : u≠0 ∧ |(Algebra.norm ℚ (u:K):ℚ)|≤B^H := by
    obtain rfl : u=z := Finset.mem_singleton.mp h
    rw [absNorm_span_eq_abs_fieldNorm,←Real.rpow_mul_natCast bp.le] at sz
    exact ⟨nz,sz.trans (Real.rpow_le_rpow_of_exponent_le one (le_max_right ..))⟩
  obtain ⟨P,small,_,avoidP⟩ := (choose B t₃).2 S (B^(4/5:ℝ)) card le_rfl size
  obtain ⟨J,big,_,avoidJ⟩ := (choose B t₃).2 S (B^(6/5:ℝ)) card (Real.rpow_le_rpow_of_exponent_le one (by norm_num)) size
  have apart : P≠J := by
    rintro rfl
    apply (not_lt_of_ge (big.2.2.1.trans small.2.2.2))
    calc 2*B^(4/5:ℝ)<B^(2/5:ℝ)*B^(4/5:ℝ) := mul_lt_mul_of_pos_right sep (Real.rpow_pos_of_pos bp _)
         _=B^(6/5:ℝ) := by rw [←Real.rpow_add bp];norm_num
  let : P.IsMaximal := small.2.1.isMaximal small.1
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field P
  let _ := Ideal.Quotient.field J
  have kp := keep (𝓞 K ⧸ P) (Ideal.Quotient.mk P)
    (fun h ↦ avoidP z (Finset.mem_singleton_self _) (Ideal.Quotient.eq_zero_iff_mem.mp h))
  obtain ⟨geoj,_,N,present,_,preserve⟩ := keep (𝓞 K ⧸ J) (Ideal.Quotient.mk J)
    (fun h ↦ avoidJ z (Finset.mem_singleton_self _) (Ideal.Quotient.eq_zero_iff_mem.mp h))
  apply box B t₁ P J small big apart F hom kp.1.irreducible.ne_zero
    (shiftPrime_largeCharacteristic K large big (Ideal.Quotient.mk J) Ideal.mk_ker) geoj ⟨N,present,preserve member⟩
  rcases vertices with six|⟨ten,coeff,free⟩
  · exact Or.inl six
  refine Or.inr ⟨ten,?_⟩
  intro h shift closed
  by_contra nonzero
  have survives := nonvertex B t₂ F (hom.map _) coeff free P small J big apart.symm h shift nonzero
  rw [shiftIntegralPolar_map] at survives
  exact survives (by simpa only [vertex,Set.mem_ofPred_eq,polar,shiftIntegralPolar,smul_eq_C_mul] using closed)

/-- The sharp projective estimate on every original height ball for the
generic six- through ten-output subfamilies. -/
theorem quaternaryFinite_geometricSharp (K : Type) [Field K] [NumberField K] (f n : ℕ)
    (lo : 6≤f) (hi : f≤10) : sharp K n (fun F _ ↦ geomNormal F 4 f finiteBaseGeneric) := by
  by_cases fit : f+4≤n
  · apply sharp_of_scaledIntegralBoxes K n _ (fun geo nz shape ↦ geomNormal_cubic_scale geo.1 nz shape)
    intro A one
    obtain ⟨c,cp,_,_,B₀,box⟩ := quaternaryFinite_geometricIntegralBox good budget difference gauss base ι orth fourier
      K f n (by omega) hi fit A 1 one le_rfl
    exact ⟨c,cp,B₀,fun B high F hom width geo shape ↦ box B high F hom width geo shape (Or.inl lo)⟩
  refine ⟨1,one_pos,?_⟩
  rintro F _ B _ ⟨M,⟨L,onto,_⟩,_⟩
  exact (fit (by simpa [finrank_prod] using LinearMap.finrank_le_finrank_of_surjective onto)).elim

/-- The low-coefficient, short-free projective estimate in the full
original ambient dimension, including both middle-height windows. -/
theorem quaternaryFinite_geometricShortFree (K : Type) [Field K] [NumberField K] (f n : ℕ)
    (lo : 4≤f) (hi : f≤10) (ten : 10≤n) (fit : f+4≤n) :
    ∃ R ≥ (1:ℝ), sharp K n (fun F B ↦ geomNormal F 4 f finiteBaseGeneric ∧
      coeffHeight F≤B^(19/25:ℝ) ∧ shortFree F (R*B)) := by
  apply shortFreeSharp_of_integralBoxes K n ten _ (fun geo nz shape ↦ geomNormal_cubic_scale geo.1 nz shape)
  intro A one
  obtain ⟨c,cp,R,ro,B₀,box⟩ := quaternaryFinite_geometricIntegralBox good budget difference gauss base ι orth fourier
    K f n lo hi fit 2 A (by norm_num) one
  exact ⟨c,cp,R,ro,B₀,fun B high F hom width geo shape coeff free ↦
    box B high F hom width geo shape (Or.inr ⟨ten,coeff,free⟩)⟩

theorem quaternaryFinite_geometricMiddle : finiteBaseFourMiddle ∧ finiteBaseFiveMiddle := by
  constructor
  · intro K _ _
    obtain ⟨R,ro,count⟩ := quaternaryFinite_geometricShortFree good budget difference gauss base ι orth fourier
      K 4 10 (by decide) (by decide) (by decide) (by decide)
    exact ⟨R,ro,count.withEpsilon.monoFamily fun _ _ _ h ↦ ⟨h.1,h.2.2.1.le,h.2.2.2⟩⟩
  intro K _ _ n ten _
  obtain ⟨R,ro,count⟩ := quaternaryFinite_geometricShortFree good budget difference gauss base ι orth fourier
    K 5 n (by decide) (by decide) ten (by omega)
  exact ⟨R,ro,count.withEpsilon.monoFamily fun _ _ _ h ↦ ⟨h.2.1,h.2.2.2.1.le,h.2.2.2.2⟩⟩

/-- The finite-base estimate for four normal variables reduces to the small-image counts at four
and five outputs. At six outputs a small image has a ground-field model, so the count for a
descended singular plane applies. -/
theorem quaternaryFinite_iff_smallImageRemaining (small : Claim.basesThroughFive) (ground : Claim.descendedSingularPlane)
    (ternary : Claim.ternaryQuadricsOrRankOneSection) (seven : Claim.cubicSevenfolds)
    (cut : Claim.strongCoefficientCutoff) : Claim.finiteFourNormalBase ↔ finiteBaseSmallImageRemaining := by
  rw [finiteFourNormalBase_iff_originalCounts small ground ternary seven cut]
  refine ⟨fun h ↦ h.2.2.1,fun rem ↦ ?_⟩
  obtain ⟨four,five⟩ := quaternaryFinite_geometricMiddle good budget difference gauss base ι orth fourier
  refine ⟨four,five,rem,?_⟩
  intro K _ _ n
  let width (i : Fin 5) := i.val+6
  have bounds (i : Fin 5) : sharp K n (fun F _ ↦ geomNormal F 4 (width i) finiteBaseGeneric) :=
    quaternaryFinite_geometricSharp good budget difference gauss base ι orth fourier K (width i) n
      (by dsimp [width];omega) (by dsimp [width];omega)
  choose c pos estimate using bounds
  refine ⟨∑ i,c i,(pos 0).trans_le (Finset.single_le_sum (fun j _ ↦ (pos j).le) (Finset.mem_univ 0)),?_⟩
  rintro F geo B two ⟨f,M,model,lo,hi,finite,gen,_⟩
  let i : Fin 5 := ⟨f-6,by omega⟩
  have eq : width i=f := by dsimp [width,i];omega
  have shape : geomNormal F 4 (width i) finiteBaseGeneric := eq ▸ ⟨M,model,finite,gen⟩
  exact (estimate i F geo B two shape).weaken (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ ↦ (pos j).le) (Finset.mem_univ i)) (by positivity))

end
end DimensionGrowth
