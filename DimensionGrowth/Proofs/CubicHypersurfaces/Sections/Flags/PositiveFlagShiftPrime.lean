/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.GoodReduction.MaskedExceptionalPrime
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.OriginalHyperplaneReduction
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.PositiveBinaryFlagSpecialization
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicHeights

/-! Specialization of a positive binary output on the given original
hyperplane at the very prime furnishing the exceptional-shift estimates. -/

public noncomputable section
open NumberField Module Filter MvPolynomial
namespace DimensionGrowth

/-- The positive-output conclusion on the actual reduction of H,
including the comparison for original integral displacements. -/
@[expose] def positiveFlagReductionAt {K : Type} [Field K] [NumberField K] {n : ℕ}
    (F : Poly (𝓞 K) n) (H : Submodule K (Vec K n)) (p₀ : ℕ) (J : Ideal (𝓞 K)) : Prop :=
  ∀ (k : Type) [Field k] (φ : 𝓞 K →+* k), RingHom.ker φ=J →
    let r := (algebraMap k (Alg k)).comp φ
    p₀ < ringChar k ∧ geoForm 3 (MvPolynomial.map φ F) ∧
    positiveBinaryFlag (geometric (MvPolynomial.map φ F)) (integralPlaneReduction H r) ∧
    baseSpace (integralPlaneReduction H φ)=integralPlaneReduction H r ∧
    ∀ h : Vec (𝓞 K) n, inReduction H J h ↔ φ ∘ h∈integralPlaneReduction H φ

/-- Given a positive geometric flag on a K-rational hyperplane of
polynomial height, the same large prime both supplies `Claim.onePrimeForShifts` and
retains a positive flag on the reduction of that hyperplane. This
reduction is the span of its actual integral points. All constants
precede the equation, spaces, height, smaller prime and residue maps. -/
@[expose] def positiveFlagPrimeAvoidance : Prop :=
  ∀ (K : Type) [Field K] [NumberField K]
    (n : ℕ) (hn : 4 ≤ n) (A W : ℝ) (one : 1 ≤ A) (outer : 1 ≤ W) (p₀ : ℕ) (d : ℝ),
    ∃ C B₀ : ℝ, 1 ≤ C ∧ ∀ (F : Poly (𝓞 K) n) (H D : Submodule K (Vec K n)) (B : ℝ),
      B₀ ≤ B → let f := MvPolynomial.map (algebraMap (𝓞 K) K) F
      geoForm 3 f → largeCoefficients f (A*B^(19/25:ℝ)) → finrank K H+1=n →
      planeHeight H ≤ A*B^A → planeHeight D ≤ A*B^A →
      positiveBinaryFlag (geometric f) (baseSpace H) →
      ∀ I ∈ primeDyad K (B^(4/5:ℝ)), ∀ b : 𝓞 K, b≠0 → ((Ideal.span {b}).absNorm:ℝ) ≤ B^d →
        ∃ J ∈ primeDyad K (B^(6/5:ℝ)), J≠I ∧ b∉J ∧
          shiftBoxCongruences F J W B C ∧ shiftPrimeEstimates F D B A C I J ∧ positiveFlagReductionAt F H p₀ J

theorem positiveFlag_sameShiftPrime_of_shiftPrime (select : Claim.onePrimeForShifts) : positiveFlagPrimeAvoidance := by
  intro K _ _ n hn A W one outer p₀ d
  obtain ⟨t,ht,normal⟩ := hyperplane_integralNormal K n A
  obtain ⟨u,_,coeffCap⟩ := constant_times_power_bound A (19/25)
  let w := max u t
  have wt : t ≤ w := le_max_right ..
  obtain ⟨e,certificate⟩ := positiveBinaryFlag_reductionCertificate K n (by omega)
  obtain ⟨C,B₁,oc,primes⟩ := select K n hn A W one outer (w*e+t+d)
  let p := max p₀ 2
  obtain ⟨B₂,large⟩ := eventually_atTop.mp ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<6/5)).eventually_gt_atTop
    ((p:ℝ)^finrank ℚ K))
  refine ⟨C,max 2 (max B₁ B₂),oc,?_⟩
  intro F H D B high f geo coeff hyper hH hD positive I inI b nb normB
  obtain ⟨big,h₁,h₂⟩ := (max_le_iff.mp high).imp_right max_le_iff.mp
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  have scale : 2 ≤ B^w := big.trans (by simpa using Real.rpow_le_rpow_of_exponent_le bo (ht.trans wt))
  obtain ⟨a,i,ni,ker,narrow,pivotNorm⟩ := normal B big H hyper hH
  have coeffBound (d) (hd : d∈F.support) : integralWidth (F.coeff d:K) (B^w) := by
    have mem : d∈f.support := by simpa only [f,support_map_of_injective F RingOfIntegers.coe_injective] using hd
    have bound : integralWidth (F.coeff d:K) (A*B^(19/25:ℝ)) := by simpa only [f,coeff_map] using coeff d mem
    exact ⟨bound.1,fun v ↦ (bound.2 v).trans ((coeffCap B big).trans
      (Real.rpow_le_rpow_of_exponent_le bo (le_max_left ..)))⟩
  have normalBound (j) : integralWidth (a j:K) (B^w) := ⟨(narrow j).1,fun v ↦
    ((narrow j).2 v).trans (Real.rpow_le_rpow_of_exponent_le bo wt)⟩
  let g := (algebraMap K (Alg K)).comp (algebraMap (𝓞 K) K)
  have inj : Function.Injective g := (algebraMap K (Alg K)).injective.comp RingOfIntegers.coe_injective
  have na : (fun j ↦ (a j:K))≠0 := fun h ↦ ni (RingOfIntegers.coe_injective (congrFun h i))
  have ng : g ∘ a≠0 := fun h ↦ ni (inj ((congrFun h i).trans g.map_zero.symm))
  have original : baseSpace H=(dotProductEquiv (Alg K) (Fin n) (g ∘ a)).ker :=
    ker ▸ normalKernel_baseChange na
  have mapped : geometric f=MvPolynomial.map g F := MvPolynomial.map_map ..
  have intHom : F.IsHomogeneous 3 := IsHomogeneous.of_map RingOfIntegers.coe_injective geo.1
  obtain ⟨z,nz,sz,retain⟩ := certificate F a (B^w) scale intHom coeffBound normalBound ng
    (mapped ▸ original ▸ positive)
  have prod : ((Ideal.span {z*a i}).absNorm:ℝ) ≤ B^(w*e+t) := by
    rw [←Ideal.span_singleton_mul_span_singleton,map_mul,Nat.cast_mul,Real.rpow_add bp,Real.rpow_mul_natCast bp.le]
    exact mul_le_mul sz pivotNorm (Nat.cast_nonneg _) (pow_nonneg (Real.rpow_nonneg bp.le _) _)
  have allNorm : ((Ideal.span {z*a i*b}).absNorm:ℝ) ≤ B^(w*e+t+d) := by
    rw [←Ideal.span_singleton_mul_span_singleton,map_mul,Nat.cast_mul,Real.rpow_add bp]
    exact mul_le_mul prod normB (Nat.cast_nonneg _) (Real.rpow_nonneg bp.le _)
  obtain ⟨J,inJ,neq,allKept,good,raw,bounds⟩ := primes F D B h₁ geo hD coeff I inI (z*a i*b)
    (mul_ne_zero (mul_ne_zero nz ni) nb) allNorm
  have kept : z*a i∉J := fun mem ↦ allKept (J.mul_mem_right _ mem)
  have keepZ : z∉J := fun mem ↦ kept (J.mul_mem_right _ mem)
  have keepI : a i∉J := fun mem ↦ kept (J.mul_mem_left _ mem)
  refine ⟨J,inJ,neq,fun mem ↦ allKept (J.mul_mem_left _ mem),raw,bounds,?_⟩
  intro k _ φ res r
  have ch := shiftPrime_largeCharacteristic K (large B h₂) inJ φ res
  have charTwo : 2 < ringChar (Alg k) := ((le_max_right ..).trans_lt ch).trans_eq (Algebra.ringChar_eq k (Alg k))
  let : NeZero (2:Alg k) := ⟨fun zero ↦ charTwo.not_ge (Nat.le_of_dvd (by decide : 0<2)
    ((ringChar.spec (Alg k) 2).mp (by simpa using zero)))⟩
  have pi : φ (a i)≠0 := fun zero ↦ keepI (res ▸ zero)
  have pr : r (a i)≠0 := fun zero ↦ pi ((algebraMap k (Alg k)).injective (zero.trans (map_zero _).symm))
  have ground := integralHyperplane_reductionSpan a i ker φ pi
  have geom := integralHyperplane_reductionSpan a i ker r pr
  obtain ⟨_,flag⟩ := retain k φ (fun zero ↦ keepZ (res ▸ zero))
  let : J.IsMaximal := inJ.2.1.isMaximal inJ.1
  refine ⟨(le_max_left ..).trans_lt ch,good k φ res,?_,?_,?_⟩
  · rw [geom,geometric,MvPolynomial.map_map]
    exact flag
  · rw [ground,geom]
    exact normalKernel_baseChange (fun h ↦ pi (congrFun h i))
  · intro x
    rw [ground]
    exact hyperplane_inReduction_iff a i ker keepI φ res x

/-- The published counting input supplies the shift-prime premise. -/
theorem positiveFlag_sameShiftPrime_avoiding (pub : Claim.publishedCounting) : positiveFlagPrimeAvoidance :=
  positiveFlag_sameShiftPrime_of_shiftPrime (onePrimeForShifts_of_counting pub)

/-- The positive flag and all the shift estimates at one prime. -/
theorem positiveFlag_sameShiftPrime (pub : Claim.publishedCounting) (K : Type) [Field K] [NumberField K]
    (n : ℕ) (hn : 4 ≤ n) (A : ℝ) (one : 1 ≤ A) (p₀ : ℕ) :
    ∃ C B₀ : ℝ, 1 ≤ C ∧ ∀ (F : Poly (𝓞 K) n) (H D : Submodule K (Vec K n)) (B : ℝ),
      B₀ ≤ B → let f := MvPolynomial.map (algebraMap (𝓞 K) K) F
      geoForm 3 f → largeCoefficients f (A*B^(19/25:ℝ)) → finrank K H+1=n →
      planeHeight H ≤ A*B^A → planeHeight D ≤ A*B^A → positiveBinaryFlag (geometric f) (baseSpace H) →
      ∀ I ∈ primeDyad K (B^(4/5:ℝ)), ∃ J ∈ primeDyad K (B^(6/5:ℝ)), J≠I ∧
        shiftPrimeEstimates F D B A C I J ∧ positiveFlagReductionAt F H p₀ J := by
  obtain ⟨C,B₀,oc,choose⟩ := positiveFlag_sameShiftPrime_avoiding pub K n hn A 1 one le_rfl p₀ 0
  refine ⟨C,B₀,oc,?_⟩
  intro F H D B hi f geo coeff hyper hH hD pos I inI
  obtain ⟨J,mem,neq,_,_,props⟩ := choose F H D B hi geo coeff hyper hH hD pos I inI 1 one_ne_zero (by simp)
  exact ⟨J,mem,neq,props⟩

end DimensionGrowth
