/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagGeometryPrime
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.SectionVertexSaturatedReduction

/-! The exceptional shift prime retains the saturated original section
vertex, its positive geometric flag and an additional bounded certificate. -/

public noncomputable section
open NumberField Module MvPolynomial
namespace DimensionGrowth

/-- The actual vertex of the reduced section over the residue field
and over its algebraic closure, including the original shift test. -/
@[expose] def sectionVertexReductionAt {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Poly (𝓞 K) n) (H : Submodule K (Vec K n)) (J : Ideal (𝓞 K)) : Prop :=
  let E := sectionVertexSpace (MvPolynomial.map (algebraMap (𝓞 K) K) F) H
  ∀ (k : Type) [Field k] (φ : 𝓞 K →+* k), RingHom.ker φ=J →
    let r := (algebraMap k (Alg k)).comp φ
    let Eₖ := sectionVertexSpace (MvPolynomial.map φ F) (integralPlaneReduction H φ)
    let E' := sectionVertexSpace (geometric (MvPolynomial.map φ F)) (integralPlaneReduction H r)
    integralPlaneReduction E φ=Eₖ ∧ integralPlaneReduction E r=E' ∧ baseSpace Eₖ=E' ∧
      ∀ h : Vec (𝓞 K) n, inReduction E J h ↔ r ∘ h∈E'

/-- In `Claim.onePrimeForShifts` the given displacement plane is the original section
vertex. Its saturated reduction is exactly the section vertex used
in the geometric local estimates. A further certificate can still be
chosen after the small prime and before this same large prime. -/
@[expose] def positiveFlagVertexPrimeAvoidance : Prop :=
  ∀ (K : Type) [Field K] [NumberField K]
    (n : ℕ) (hn : 4 ≤ n) (A W : ℝ) (one : 1 ≤ A) (outer : 1 ≤ W) (p₀ : ℕ) (d : ℝ),
    ∃ C B₀ : ℝ, 1 ≤ C ∧ ∀ (F : Poly (𝓞 K) n) (H : Submodule K (Vec K n)) (B : ℝ),
      B₀ ≤ B → let f := MvPolynomial.map (algebraMap (𝓞 K) K) F
      let E := sectionVertexSpace f H
      geoForm 3 f → 8 ≤ effective f → singularCodim f 3 → largeCoefficients f (A*B^(19/25:ℝ)) → finrank K H+1=n →
      planeHeight H ≤ A*B^A → planeHeight E ≤ A*B^A → positiveBinaryFlag (geometric f) (baseSpace H) →
      ∀ I ∈ primeDyad K (B^(4/5:ℝ)), ∀ b : 𝓞 K, b≠0 → ((Ideal.span {b}).absNorm:ℝ) ≤ B^d →
        ∃ J ∈ primeDyad K (B^(6/5:ℝ)), J≠I ∧ b∉J ∧ shiftBoxCongruences F J W B C ∧ shiftPrimeEstimates F E B A C I J ∧
          positiveFlagReductionAt F H p₀ J ∧ positiveFlagGeometryAt F H J ∧ sectionVertexReductionAt F H J

theorem positiveFlagVertex_of_shiftPrime (select : Claim.onePrimeForShifts) : positiveFlagVertexPrimeAvoidance := by
  intro K _ _ n hn A W one outer p₀ d
  obtain ⟨t,_,certificate⟩ := sectionVertex_saturatedCertificate K n A
  obtain ⟨C,B₁,oneC,primes⟩ := positiveFlagGeometry_of_shiftPrime select K n hn A W one outer (max p₀ 2) (t+d)
  refine ⟨C,max 2 B₁,oneC,?_⟩
  intro F H B high f E geo rank cod coeff hyper hH hE positive I inI b nb norm
  obtain ⟨two,big⟩ := max_le_iff.mp high
  have bp : 0 < B := by linarith
  have intHom : F.IsHomogeneous 3 := IsHomogeneous.of_map RingOfIntegers.coe_injective geo.1
  obtain ⟨z,nz,hz,keep⟩ := certificate F H B two intHom coeff hyper hH hE
  have budget : ((Ideal.span {z*b}).absNorm:ℝ) ≤ B^(t+d) := by
    rw [←Ideal.span_singleton_mul_span_singleton,map_mul,Nat.cast_mul,Real.rpow_add bp]
    exact mul_le_mul hz norm (Nat.cast_nonneg _) (Real.rpow_nonneg bp.le _)
  obtain ⟨J,inJ,neq,retained,raw,estimates,flags,geometry⟩ := primes F H E B big geo rank cod coeff hyper hH hE positive
    I inI (z*b) (mul_ne_zero nz nb) budget
  have sz : z∉J := fun h ↦ retained (J.mul_mem_right _ h)
  refine ⟨J,inJ,neq,fun h ↦ retained (J.mul_mem_left _ h),raw,estimates,?_,geometry,?_⟩
  · intro k _ φ res
    have flag := flags k φ res
    exact ⟨(le_max_left ..).trans_lt flag.1,flag.2⟩
  · intro k _ φ res r Eₖ E'
    have char : 2 < ringChar k := (le_max_right ..).trans_lt (flags k φ res).1
    have char' := char.trans_eq (Algebra.ringChar_eq k (Alg k))
    let : NeZero (2:k) := ⟨fun z ↦ char.not_ge (Nat.le_of_dvd (by decide) ((ringChar.spec k 2).mp (by simpa using z)))⟩
    let : NeZero (2:Alg k) := ⟨fun z ↦ char'.not_ge
      (Nat.le_of_dvd (by decide) ((ringChar.spec (Alg k) 2).mp (by simpa using z)))⟩
    have g : φ z≠0 := fun zero ↦ sz (res ▸ zero)
    have gr : r z≠0 := fun zero ↦ g ((algebraMap k (Alg k)).injective (zero.trans (map_zero _).symm))
    have eqRes : RingHom.ker r=J := by
      rw [←res]
      ext t
      change algebraMap k (Alg k) (φ t)=0 ↔ φ t=0
      exact map_eq_zero_iff _ (algebraMap k (Alg k)).injective
    have ground : integralPlaneReduction E φ=Eₖ := keep k φ g
    have geom : integralPlaneReduction E r=E' := by
      dsimp only [E',geometric]
      rw [MvPolynomial.map_map]
      exact keep (Alg k) r gr
    let : J.IsMaximal := inJ.2.1.isMaximal inJ.1
    exact ⟨ground,geom,ground ▸ (integralPlaneReduction_fieldExtension (l:=Alg k) E φ).trans geom,fun h ↦
      geom ▸ inReduction_iff_integralPlaneReduction E r eqRes h⟩

/-- The published counting input supplies the shift-prime premise. -/
theorem positiveFlag_vertexShiftPrime_avoiding (pub : Claim.publishedCounting) : positiveFlagVertexPrimeAvoidance :=
  positiveFlagVertex_of_shiftPrime (onePrimeForShifts_of_counting pub)

end DimensionGrowth
