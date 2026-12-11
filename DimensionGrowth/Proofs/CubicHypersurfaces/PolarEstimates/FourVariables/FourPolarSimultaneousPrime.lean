/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MidpointShiftPrime
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarReductionCertificate
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicHeights

/-! The global dimensional tests and the individual midpoint tests of
the polar pencil estimates in singular codimension four at one and the same degree-one prime. -/

@[expose] public noncomputable section
open MvPolynomial NumberField Module
namespace DimensionGrowth

/-- The first comparison includes the cubic cut on the Hessian locus.
The second compares the dimension of parameter loci of polar fibres. -/
def polarDisplacementSpecializes {k l : Type} [Field k] [Field l] {n : ℕ} (f : Poly k n)
    (g : Poly l n) : Prop :=
  (∀ (r : Fin (n+1)) (cut : Bool),
    affineDim {h | (cut=true → eval h g=0) ∧ (hessian g h).rank≤r.val} =
      affineDim {h | (cut=true → eval h f=0) ∧ (hessian f h).rank≤r.val}) ∧
  ∀ (d : Fin (n+1)) (P : WithBot ℕ∞ → Prop),
    dimAtMost {h | P (affineDim (polarInfinity f h))} d.val →
    dimAtMost {h | P (affineDim (polarInfinity g h))} d.val

/-- Uniform in the integral cubic, its coefficients, the small prime
and a prescribed extra certificate. The exceptional shifts test their
own complete midpoint fibre, not just the dimensions of strata. -/
theorem fourPolar_commonPrime (K : Type) [Field K] [NumberField K] (n : ℕ)
    (A W : ℝ) (hA : 1 ≤ A) :
    ∃ C > (0:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, let L := B^(1/5:ℝ); let Q := B^(6/5:ℝ)
      ∀ (I : Ideal (𝓞 K)), I∈primeDyad K (B^(4/5:ℝ)) → ∀ (F : Poly (𝓞 K) n),
      let f := map (algebraMap (𝓞 K) K) F
      geoForm 3 f → largeCoefficients f (A*B^(19/25:ℝ)) →
      ∀ z : 𝓞 K, z ≠ 0 → ((Ideal.span {z}).absNorm:ℝ) ≤ B^W →
        ∃ J ∈ primeDyad K Q, J.absNorm.Prime ∧ J ≠ I ∧ z∉J ∧
          (∀ (k : Type) [Field k] (ρ : 𝓞 K →+* k), RingHom.ker ρ=J →
            geoForm 3 (map ρ F) ∧ polarDisplacementSpecializes (geometric f) (geometric (map ρ F))) ∧
          CardBound {h∈shiftPool (K:=K) n I B | ¬preservesPolarShift K F h J} (C*L^n*Real.log Q/Q) := by
  obtain ⟨u,hu,cap⟩ := constant_times_power_bound A (19/25)
  obtain ⟨a,_,integral⟩ := shiftCubic_reductionCertificate K n A
  obtain ⟨d,polarCert⟩ := polarDisplacement_reductionCertificate K n
  let H := max u (a+u*d+W)
  have uh : u≤H := le_max_left ..
  obtain ⟨C,cp,B₁,primes⟩ := midpointShift_goodPrime K n H (hu.trans uh)
  refine ⟨C,cp,max 2 B₁,?_⟩
  intro B high L Q I small F f geo coeff z nz size
  obtain ⟨two,time⟩ := max_le_iff.mp high
  have bo : 1≤B := by linarith
  have bp := zero_lt_one.trans_le bo
  have scale : 2≤B^u := two.trans (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le bo hu)
  have widths (v) : integralWidth (F.coeff v:K) (B^u) := by
    by_cases mem : v∈f.support
    · have w : integralWidth (F.coeff v:K) (A*B^(19/25:ℝ)) := by simpa only [f,coeff_map] using coeff v mem
      exact ⟨w.1,fun p ↦ (w.2 p).trans (cap B two)⟩
    · have vanish : (F.coeff v:K)=0 := by simpa only [f,coeff_map] using notMem_support_iff.mp mem
      rw [vanish]
      exact ⟨isIntegral_zero,fun p ↦ by simp [finrank_pos.ne',Real.rpow_nonneg bp.le]⟩
  have deg := (IsHomogeneous.of_map RingOfIntegers.coe_injective geo.1).totalDegree_le
  obtain ⟨s,ns,ss,irr⟩ := integral B two F geo coeff
  obtain ⟨v,nv,sv,dim⟩ := polarCert (B^u) scale F deg widths
  have combined : ((Ideal.span {s*v*z}).absNorm:ℝ) ≤ B^H := by
    rw [←Real.rpow_mul_natCast bp.le] at sv
    apply le_trans _ (Real.rpow_le_rpow_of_exponent_le bo (le_max_right ..))
    rw [←Ideal.span_singleton_mul_span_singleton,←Ideal.span_singleton_mul_span_singleton,
      map_mul,map_mul,Nat.cast_mul,Nat.cast_mul,Real.rpow_add bp,Real.rpow_add bp]
    exact mul_le_mul (mul_le_mul ss sv (Nat.cast_nonneg _) (Real.rpow_nonneg bp.le _))
      size (Nat.cast_nonneg _) (mul_nonneg (Real.rpow_nonneg bp.le _) (Real.rpow_nonneg bp.le _))
  have wide (v) : integralWidth (F.coeff v:K) (B^H) := ⟨(widths v).1,fun w ↦
    ((widths v).2 w).trans (Real.rpow_le_rpow_of_exponent_le bo uh)⟩
  obtain ⟨J,big,prime,distinct,all,shift⟩ := primes B time I small F deg wide (s*v*z)
    (mul_ne_zero (mul_ne_zero ns nv) nz) combined
  have svGood : s*v∉J := fun h ↦ all (J.mul_mem_right z h)
  refine ⟨J,big,prime,distinct,fun h ↦ all (J.mul_mem_left _ h),?_,shift⟩
  intro k _ ρ ker
  have keepS : ρ s ≠ 0 := fun h ↦ svGood (J.mul_mem_right _ (ker ▸ h : s∈J))
  have keepV : ρ v ≠ 0 := fun h ↦ svGood (J.mul_mem_left _ (ker ▸ h : v∈J))
  exact ⟨irr k ρ keepS,dim k ρ keepV⟩

end DimensionGrowth
