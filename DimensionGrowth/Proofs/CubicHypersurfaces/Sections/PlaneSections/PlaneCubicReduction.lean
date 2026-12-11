/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.GoodReduction.SmoothReduction
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneCubicMonomialWidths

/-! Uniform good primes for ternary cubics with bounded integral
coefficients, using the single family of the ten cubic monomials. -/

public noncomputable section
open MvPolynomial NumberField
namespace DimensionGrowth

private abbrev CubicExponent := ↥ternaryCubicExponents

private def cubicEntry := Fintype.equivFin CubicExponent

private def cubicParameters {R : Type} [CommRing R] (F : Poly R 3) :
    Vec R (Fintype.card CubicExponent) :=
  fun i ↦ F.coeff (cubicEntry.symm i).val

private def cubicFamily : Poly (Poly ℤ (Fintype.card CubicExponent)) 3 :=
  ∑ d : CubicExponent, monomial d.val (X (cubicEntry d))

private theorem cubicFamily_specialize {R : Type} [CommRing R] (F : Poly R 3)
    (hom : F.IsHomogeneous 3) :
    MvPolynomial.map (aeval (cubicParameters F) : _ →ₐ[ℤ] R).toRingHom cubicFamily = F := by
  classical
  ext d
  simp only [cubicFamily,map_sum,map_monomial,coeff_sum,coeff_monomial,AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe,aeval_X,cubicParameters,Equiv.symm_apply_apply]
  by_cases hd : d ∈ ternaryCubicExponents
  · rw [Finset.sum_eq_single (⟨d,hd⟩ : CubicExponent)]
    · simp
    · intro e _ ne
      simp [show e.val ≠ d from fun eq ↦ ne (Subtype.ext eq)]
    · simp
  · rw [Finset.sum_eq_zero fun e _ ↦ (show (if e.val = d then F.coeff e.val else 0) = 0 by
      simp [show e.val ≠ d from fun eq ↦ hd (eq ▸ e.property)])]
    apply (notMem_support_iff.mp ?_).symm
    intro h
    apply hd
    rw [mem_ternaryCubicExponents,Finsupp.degree_eq_weight_one]
    exact hom (mem_support_iff.mp h)

/-- The size threshold depends on the field and the coefficient exponent.
For every integral smooth cubic in that range and every permitted dyadic
scale there is a prime of smooth reduction, including geometric smoothness. -/
theorem smoothPlaneCubic_goodReduction (good : Claim.goodReduction) (K : Type) [Field K] [NumberField K]
    (A η : ℝ) (hA : 1 ≤ A) (hη : 0 < η) :
    ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ X ≥ B^η, ∀ (F : Poly (𝓞 K) 3), F.IsHomogeneous 3 →
      (∀ d, integralWidth (F.coeff d : K) (B^A)) →
      singularCone (geometric (MvPolynomial.map (algebraMap (𝓞 K) K) F)) ⊆ {0} →
      ∃ q : PrimeSpectrum (𝓞 K), q.asIdeal ∈ primeDyad K X ∧ q.asIdeal.absNorm.Prime ∧
        ∀ (l : Type) [Field l] [IsAlgClosed l] (ρ : 𝓞 K →+* l), RingHom.ker ρ = q.asIdeal →
          singularCone (MvPolynomial.map ρ F) ⊆ {0} := by
  obtain ⟨B₀,primes⟩ := smoothFamily_goodPrime good K cubicFamily A η hA hη
  refine ⟨B₀,?_⟩
  intro B hB X hX F hom bounds smooth
  have prime := primes B hB X hX (cubicParameters F) (fun i ↦ bounds _)
  simp only [cubicFamily_specialize F hom] at prime
  exact prime smooth

end DimensionGrowth
