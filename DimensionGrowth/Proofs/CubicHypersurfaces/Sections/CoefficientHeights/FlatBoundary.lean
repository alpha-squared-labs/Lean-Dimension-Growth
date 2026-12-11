/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.BoundaryParameters
public import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.BoundaryDepth
import Mathlib.RingTheory.Localization.AsSubring

/-! The ordinary boundary estimate on the actual flat closure in the strong coefficient-height cutoff. -/

public noncomputable section
open IsLocalRing MvPolynomial
namespace DimensionGrowth

/-- Lifting the cut from the global contraction only requires inclusion
in the localized special ideal. No reduction commutes with a radical here. -/
private theorem localBoundary_highPieces {K k R : Type} [Field K] [Field k] [Fintype k]
    [CommRing R] [IsLocalRing R] (I : Ideal (Poly K 4)) (hI : IsProjectiveIdeal I)
    (red : Integers K →+* k) (hc : 5 < ringChar k)
    (hinfty : dimAtMost {x ∈ zeroLocus (Alg k) (integralClosureEquations I red) | x 0 = 0} 1)
    (b : Integers K →+* R) (ι : R →+* K) (ρ : R →+* k)
    (hι : ι.comp b = algebraMap (Integers K) K) (hρ : ρ.comp b = red)
    (surj : Function.Surjective ρ) :
    ∃ m > 0, ∃ M : ℕ, ∀ t ≥ M, ∀ f : Poly R 4, f.IsHomogeneous t →
      ∃ u v : Poly R 4, u.IsHomogeneous (t-1) ∧ v.IsHomogeneous (t-m) ∧
        map ι (f-(u*X 0+v*∑ i : Fin 4, X i^m)) ∈ I := by
  obtain ⟨m, hm, cut⟩ := boundarySpecial_cut I hI red hc hinfty
  let J := I.comap (map ι)
  let H : Poly R 4 := ∑ i : Fin 4, X i ^ m
  let T : Ideal (Poly R 4) := J ⊔ Ideal.span {X 0, H}
  have im (g : Poly R 4) (hg : g ∈ T) : map ρ g ∈ T.map (map ρ) :=
    Ideal.mem_map_of_mem (map ρ) hg
  have inc : integralClosureEquations I red ≤ T.map (map ρ) := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro f hf
    have hg : map b f ∈ J := by
      change map ι (map b f) ∈ I
      rwa [map_map, hι]
    change map red f ∈ T.map (map ρ)
    simpa only [map_map, hρ] using im (map b f) (Ideal.mem_sup_left hg)
  have cut' (i : Fin 4) : ∃ d : ℕ, X i ^ d ∈ T.map (map ρ) := by
    obtain ⟨d, hd⟩ := cut i
    refine ⟨d, sup_le inc (Ideal.span_le.mpr ?_) hd⟩
    rintro g (rfl | hg)
    · change X 0 ∈ T.map (map ρ)
      simpa only [map_X] using im (X 0) (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_insert ..)))
    · obtain rfl := Set.mem_singleton_iff.mp hg
      change (∑ i : Fin 4, X i ^ m) ∈ T.map (map ρ)
      simpa only [H, map_sum, map_pow, map_X] using im H
        (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  refine ⟨m, hm, boundary_highPieces_generated ρ surj (ker_eq_maximalIdeal ρ surj) J
    (fun g hg t ↦ ?_) (X 0) H (isHomogeneous_X R 0) (IsHomogeneous.sum _ _ _ fun i _ ↦
      isHomogeneous_X_pow i m) cut'⟩
  change map ι (homogeneousComponent t g) ∈ I
  rw [boundary_map_homogeneousComponent]
  exact hI.1 _ hg t

theorem dvr_prime_of_mem_not_mem_sq {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {π : R} (hv : π ∈ maximalIdeal R)
    (h₂ : π ∉ maximalIdeal R ^ 2) : Prime π := by
  apply Irreducible.prime
  refine ⟨fun hu ↦ notMem_maximalIdeal.mpr hu hv, ?_⟩
  intro a b he
  by_contra! h
  apply h₂
  rw [he, pow_two]
  exact Ideal.mul_mem_mul h.1 h.2

private theorem localFraction_injective {O F : Type*} [CommRing O] [IsDomain O] [Field F]
    [Algebra O F] [IsFractionRing O F] (p : Ideal O) [p.IsPrime] :
    Function.Injective (Localization.mapToFractionRing F p.primeCompl (Localization.AtPrime p)
      p.primeCompl_le_nonZeroDivisors) := by
  apply (IsLocalization.lift_injective_iff _).mpr
  intro a b
  rw [(IsLocalization.injective (Localization.AtPrime p) p.primeCompl_le_nonZeroDivisors).eq_iff,
    (IsFractionRing.injective O F).eq_iff]

/-- Specialize a homogeneous relation on the flat cone over a fixed number
field at an extension prime. The infinity-fibre dimension hypothesis concerns
the original contraction. The auxiliary projection may depend on the model. -/
theorem flatBoundaryAtPrime_mem {K k E : Type} [Field K] [NumberField K] [Field k] [Fintype k]
    [Field E] [NumberField E] [Algebra K E] (red : Integers K →+* k) (surj : Function.Surjective red)
    (hc : 5 < ringChar k) (π : Integers K) (hred : red π = 0) (h₂ : π ∉ (RingHom.ker red)^2)
    (I : Ideal (Poly K 4)) (hI : IsProjectiveIdeal I) {e : ℕ} (curve : DimDegree I 1 e)
    (hinfty : dimAtMost {x ∈ zeroLocus (Alg k) (integralClosureEquations I red) | x 0 = 0} 1)
    (a c : Poly (Integers K) 4) (he : map (algebraMap (Integers K) K) (X 0*a-C π*c) ∈ I)
    (j : Integers K →+* Integers E) (hj : ∀ s : Integers K, (j s : E) = algebraMap K E s.val)
    (P : Ideal (Integers E)) [P.IsPrime] (hcomap : P.comap j = RingHom.ker red)
    (r : ℕ) (hr : 1 ≤ r) (hpr : j π ∈ P^r) (z : Vec (Integers E) 4)
    (h0 : z 0 = 0) (hprim : ∃ i, z i ∉ P)
    (hz : (fun i ↦ (z i : E)) ∈ zeroLocus E I) : eval₂ j z a ∈ P^r := by
  let p := RingHom.ker red
  let : p.IsMaximal := RingHom.ker_isMaximal_of_surjective red surj
  let : p.IsPrime := RingHom.ker_isPrime red
  have hnπ : π ≠ 0 := fun h ↦ h₂ (h ▸ Ideal.zero_mem _)
  have hp : p ≠ ⊥ := fun h ↦ hnπ (Ideal.mem_bot.mp (h ▸ (show π ∈ p from hred)))
  have hjπ : j π ≠ 0 := by
    intro h
    have hv := hj π
    rw [h] at hv
    exact hnπ (by simpa using hv.symm)
  have hP : P ≠ ⊥ := by
    have h := Ideal.pow_le_pow_right (I := P) hr hpr
    rw [pow_one] at h
    exact fun hbot ↦ hjπ (Ideal.mem_bot.mp (hbot ▸ h))
  let : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hP
  let R := Localization.AtPrime p
  let D := Localization.AtPrime P
  let : IsDiscreteValuationRing R := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain _ hp R
  let : IsDiscreteValuationRing D := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain _ hP D
  let b := algebraMap (Integers K) R
  let d := algebraMap (Integers E) D
  let ι := (Localization.mapToFractionRing K p.primeCompl R p.primeCompl_le_nonZeroDivisors).toRingHom
  let : CharZero R := ι.charZero
  let σ := (Localization.mapToFractionRing E P.primeCompl D P.primeCompl_le_nonZeroDivisors).toRingHom
  have hι : ι.comp b = algebraMap (Integers K) K := RingHom.ext fun s ↦
    (Localization.mapToFractionRing K p.primeCompl R p.primeCompl_le_nonZeroDivisors).commutes s
  have hσ (s : Integers E) : σ (d s) = (s : E) :=
    (Localization.mapToFractionRing E P.primeCompl D P.primeCompl_le_nonZeroDivisors).commutes s
  let ρ : R →+* k := IsLocalization.lift (g := red) (fun s : p.primeCompl ↦
    isUnit_iff_ne_zero.mpr s.property)
  have hρ : ρ.comp b = red := IsLocalization.lift_comp ..
  have surjρ : Function.Surjective ρ := Function.Surjective.of_comp (hρ ▸ surj)
  obtain ⟨m,hm,M,high⟩ := localBoundary_highPieces I hI red hc hinfty b ι ρ hι hρ surjρ
  let j' := Localization.localRingHom p P j hcomap.symm
  have jmap (s : Integers K) : j' (b s) = d (j s) := Localization.localRingHom_to_map ..
  have compat : σ.comp j' = (algebraMap K E).comp ι := by
    apply IsLocalization.ringHom_ext p.primeCompl
    apply RingHom.ext
    intro s
    change σ (j' (b s)) = algebraMap K E (ι (b s))
    rw [jmap, hσ, show ι (b s) = (s : K) from RingHom.congr_fun hι s]
    exact hj s
  have hid := IsLocalization.injective D P.primeCompl_le_nonZeroDivisors
  have nonzero : d ∘ z ≠ 0 := by
    obtain ⟨i,hi⟩ := hprim
    exact fun h ↦ hi ((map_eq_zero_iff d hid).mp (congrFun h i) ▸ P.zero_mem)
  have iz : σ ∘ (d ∘ z) ∈ zeroLocus E I := by
    simpa only [Function.comp_def, hσ] using hz
  have primeπ : Prime (b π) := by
    apply dvr_prime_of_mem_not_mem_sq ((IsLocalization.AtPrime.to_map_mem_maximal_iff R p π).mpr hred)
    intro h
    apply h₂
    rw [← IsLocalization.AtPrime.under_maximalIdeal_pow p R 2]
    exact h
  have hr' : map ι (X 0*map b a-C (b π)*map b c) ∈ I := by
    simpa only [map_sub, map_mul, map_X, map_C, map_map, hι,
      show ι (b π) = (π : K) from RingHom.congr_fun hι π] using he
  have hd := flatCurveBoundary_divides ι (localFraction_injective p) I hI curve j' σ
    (localFraction_injective P) compat (d ∘ z) iz nonzero (X 0) (∑ i : Fin 4, X i^m)
    (map b a) (map b c) (isHomogeneous_X R 0) (IsHomogeneous.sum _ _ _ fun i _ ↦ isHomogeneous_X_pow i m)
    hm high primeπ (by rw [jmap]; exact (map_ne_zero_iff _ hid).mpr hjπ)
    (by simp [Function.comp_apply, h0]) hr'
  have ev : d (eval₂ j z a) = eval₂ j' (d ∘ z) (map b a) := by
    rw [hom_eval₂, eval₂_map]
    exact congrArg (fun u : Integers K →+* D ↦ eval₂ u (d ∘ z) a) (RingHom.ext fun s ↦ (jmap s).symm)
  rw [← IsLocalization.AtPrime.under_maximalIdeal_pow P D r]
  change d _ ∈ maximalIdeal D ^ r
  rw [ev]
  rw [jmap] at hd
  apply (maximalIdeal D ^ r).mem_of_dvd hd
  change j π ∈ (maximalIdeal D ^ r).under (Integers E)
  rwa [IsLocalization.AtPrime.under_maximalIdeal_pow P D r]

/-- Both transverse boundary coordinates have depth at least half the ramification index, with the
ordinary class and infinity assumptions of the strong coefficient-height cutoff. -/
theorem ordinaryBoundaryDepth : Claim.ordinaryBoundaryDepth := by
  intro K _ _ k _ _ red π q c I e surj hchar hred h₂ hq hc hbinary hI _ curve _ hmodel
    hinfty E _ _ _ j hj P z r hP hcomap hr hpr h0 hprim hz
  apply ordinaryBoundaryDepth_of_quadratic red surj π (fun h ↦ h₂ (h ▸ Ideal.zero_mem _))
    q c hq hc hbinary I hmodel j hj P hcomap r hr hpr z h0 hz
  let U : Fin 3 → Poly (Integers K) 4 := ![X 1, X 2, C π * X 3]
  let a := X 0*X 3 + eval₂Hom C U q
  let b := -(eval₂Hom C U c)
  have hrel : map (algebraMap (Integers K) K) (X 0*a-C π*b) ∈ I := by
    simpa only [a, b, sub_neg_eq_add, mul_neg, boundaryModel, U] using hmodel
  have h := flatBoundaryAtPrime_mem red surj hchar π hred h₂ I hI curve hinfty a b hrel j hj P
    hcomap r hr hpr z h0 hprim hz
  let v := eval₂Hom j z
  have vU : (fun i ↦ v (U i)) = ![z 1, z 2, j π*z 3] := by
    funext i
    fin_cases i <;> simp [v, U]
  change v a ∈ P^r at h
  change (eval₂Hom j z) (X 0*X 3 + eval₂Hom C U q) ∈ P^r at h
  rw [map_add, map_mul, eval₂Hom_X', h0, zero_mul, zero_add, map_eval₂Hom, eval₂Hom_comp_C,
    show (fun i ↦ (eval₂Hom j z) (U i)) = _ from vU] at h
  exact h

end DimensionGrowth
