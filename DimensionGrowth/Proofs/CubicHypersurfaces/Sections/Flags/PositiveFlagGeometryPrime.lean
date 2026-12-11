/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicGeometrySpecialization
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagShiftPrime
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagDescent
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicHeights

/-! Use the same prime for the shift estimates, the intrinsic hyperplane,
the dimension of the singular cone and the original effective rank. -/

public noncomputable section
open Module MvPolynomial NumberField
namespace DimensionGrowth

/-- Retained geometric data on the original hyperplane. The reduced
cubic may still have its true vertex. -/
@[expose] def positiveFlagGeometryAt {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Poly (𝓞 K) n) (H : Submodule K (Vec K n)) (J : Ideal (𝓞 K)) : Prop :=
  ∀ (k : Type) [Field k] (φ : 𝓞 K →+* k), RingHom.ker φ = J →
    let f := map (algebraMap (𝓞 K) K) F
    let g := map φ F
    effective g = effective f ∧ singularCodim g 3 ∧
    ∀ Z, maxSingularComponent (geometric g) Z → Z ⊆ (baseSpace (integralPlaneReduction H φ) : Set _)

/-- The extra certificate allows a subsequent arithmetic comparison to
use this very prime. The true shifts and diagonal use the original cubic. -/
@[expose] def positiveFlagGeometryPrimeAvoidance : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 4 ≤ n) (A W : ℝ) (one : 1 ≤ A) (outer : 1 ≤ W) (p₀ : ℕ) (d : ℝ),
    ∃ C B₀ : ℝ, 1 ≤ C ∧ ∀ (F : Poly (𝓞 K) n) (H D : Submodule K (Vec K n)) (B : ℝ),
      B₀ ≤ B → let f := map (algebraMap (𝓞 K) K) F
      geoForm 3 f → 8 ≤ effective f → singularCodim f 3 →
      largeCoefficients f (A*B^(19/25:ℝ)) → finrank K H+1=n →
      planeHeight H ≤ A*B^A → planeHeight D ≤ A*B^A → positiveBinaryFlag (geometric f) (baseSpace H) →
      ∀ I ∈ primeDyad K (B^(4/5:ℝ)), ∀ b : 𝓞 K, b ≠ 0 → ((Ideal.span {b}).absNorm:ℝ) ≤ B^d →
        ∃ J ∈ primeDyad K (B^(6/5:ℝ)), J ≠ I ∧ b ∉ J ∧
          shiftBoxCongruences F J W B C ∧ shiftPrimeEstimates F D B A C I J ∧ positiveFlagReductionAt F H p₀ J ∧ positiveFlagGeometryAt F H J

theorem positiveFlagGeometry_of_shiftPrime (select : Claim.onePrimeForShifts) : positiveFlagGeometryPrimeAvoidance := by
  intro K _ _ n hn A W one outer p₀ d
  obtain ⟨u,hu,cap⟩ := constant_times_power_bound A (19/25)
  obtain ⟨e,test⟩ := cubicGeometry_reductionCertificate K n
  obtain ⟨C,B₁,oc,primes⟩ := positiveFlag_sameShiftPrime_of_shiftPrime select K n hn A W one outer (max p₀ 3) (u*e+d)
  refine ⟨C,max 2 B₁,oc,?_⟩
  intro F H D B high f geo effectiveF cod coeff hyper hH hD positive I inI b nb normB
  obtain ⟨big,h₁⟩ := max_le_iff.mp high
  have bp : 0 < B := by linarith
  have bo : 1 ≤ B := by linarith
  have scale : 2 ≤ B^u := big.trans (by simpa using Real.rpow_le_rpow_of_exponent_le bo hu)
  have hom : F.IsHomogeneous 3 := IsHomogeneous.of_map RingOfIntegers.coe_injective geo.1
  have width (v) (hv : v ∈ F.support) : integralWidth (F.coeff v : K) (B^u) := by
    have mem : v ∈ f.support := by simpa only [f,support_map_of_injective F RingOfIntegers.coe_injective] using hv
    have narrow : integralWidth (F.coeff v : K) (A*B^(19/25:ℝ)) := by simpa only [f,coeff_map] using coeff v mem
    exact ⟨narrow.1,fun w ↦ (narrow.2 w).trans (cap B big)⟩
  obtain ⟨z,nz,sz,keep⟩ := test F (B^u) scale hom.totalDegree_le width
  have bound : ((Ideal.span {z*b}).absNorm:ℝ) ≤ B^(u*e+d) := by
    rw [←Ideal.span_singleton_mul_span_singleton,map_mul,Nat.cast_mul,Real.rpow_add bp,Real.rpow_mul_natCast bp.le]
    exact mul_le_mul sz normB (Nat.cast_nonneg _) (pow_nonneg (Real.rpow_nonneg bp.le _) _)
  obtain ⟨J,inJ,neq,out,raw,est,flag⟩ := primes F H D B h₁ geo coeff hyper hH hD positive I inI (z*b) (mul_ne_zero nz nb) bound
  refine ⟨J,inJ,neq,fun h ↦ out (J.mul_mem_left z h),raw,est,?_,?_⟩
  · intro k _ φ residue
    obtain ⟨char,data⟩ := flag k φ residue
    exact ⟨(le_max_left ..).trans_lt char,data⟩
  intro k _ φ residue f₀ g
  obtain ⟨char,good,pos,ground,_⟩ := flag k φ residue
  obtain ⟨rank,dim⟩ := keep k φ (fun zero ↦ out (J.mul_mem_right b (residue ▸ zero)))
  obtain ⟨j,orig,amb⟩ := cod
  have red : affineDim (singularCone (geometric g)) = j := dim.trans orig
  have charTwo : 2 < ringChar (Alg k) := (show 2 < ringChar k by omega).trans_eq (Algebra.ringChar_eq k (Alg k))
  let : NeZero (2:Alg k) := ⟨fun zero ↦ charTwo.not_ge (Nat.le_of_dvd (by decide : 0<2)
    ((ringChar.spec (Alg k) 2).mp (by simpa using zero)))⟩
  obtain ⟨A',S,R,normal,span,three,_⟩ := pos
  refine ⟨rank,⟨j,red,amb⟩,?_⟩
  rw [ground]
  exact normalFlag_maximalComponents (good.1.map _) normal three span
    ((effective_baseChange (E:=Alg k) g).symm ▸ rank.symm ▸ effectiveF) (by omega) red

/-- The published counting input supplies the shift-prime premise. -/
theorem positiveFlagGeometry_sameShiftPrime_avoiding (pub : Claim.publishedCounting) : positiveFlagGeometryPrimeAvoidance :=
  positiveFlagGeometry_of_shiftPrime (onePrimeForShifts_of_counting pub)

end DimensionGrowth
