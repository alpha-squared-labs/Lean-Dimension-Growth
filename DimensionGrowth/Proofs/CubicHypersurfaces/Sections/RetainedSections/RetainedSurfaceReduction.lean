/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.CubicSurfaceCertificate
public import DimensionGrowth.Proofs.Arithmetic.GoodReduction.RetainedPrimeCount

/-! Count in the original integral chart from the retained classes at a
degree-one prime with the required geometric model. The certificate for
this surface is produced before the point-dependent averaging. -/

public noncomputable section
open NumberField MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth

theorem CurveCountingInput.retainedSurface_goodModels (curvesIn : CurveCountingInput) (primes : Claim.primeIdealEstimates)
    (K : Type) [Field K] [NumberField K] {η ζ A : ℝ} (hη : 0 < η) (hz : 0 < ζ)
    (small : ζ ≤ 3/22) (hA : 1 ≤ A) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ᶠ B : ℝ in atTop, ∀ f : Poly (𝓞 K) 3,
      let g := map (algebraMap (𝓞 K) K) f
      f.totalDegree = 3 → smoothTop g → ¬ruled (geometric (affineCubicClosure g 1 0)) →
      largeCoefficients g (B^A) → ∀ M : ℝ, 0 ≤ M →
      (∀ (k : Type) [Field k] [Fintype k] (red : 𝓞 K →+* k), Function.Surjective red →
        (Fintype.card k).Prime → B^(9/22:ℝ) ≤ Fintype.card k → (Fintype.card k:ℝ) ≤ 2*B^(9/22:ℝ) →
        let h := map red f
        h.totalDegree = 3 → smoothTop h → Irreducible (geometric h) →
        CardBound (surfaceLines (geometric (affineCubicClosure h 1 0))) D →
        CardBound {a : Vec (𝓞 K) 3 | (eval a f = 0 ∧ ∀ i, integralWidth (a i:K) B) ∧
          retainedTangentAt (RingHom.ker red) f a (B^(3/22-ζ))} M) →
      CardBound (zeroBox g B) (C*B^(1+η) + 2*M) := by
  obtain ⟨D,d,hD,certificate⟩ := retainedCubic_certificate K
  let E := A*((d:ℝ)+1)
  have aE : A ≤ E := le_mul_of_one_le_right (zero_le_one.trans hA)
    (by have := Nat.cast_nonneg (α := ℝ) d; linarith)
  obtain ⟨C,hC,average⟩ := curvesIn.retainedTangent_surfaceCount primes K hη hz small (hA.trans aE)
  refine ⟨C,D,hC,hD,?_⟩
  filter_upwards [average,eventually_ge_atTop (2:ℝ)] with B avg hB
  intro f g deg smooth nr size M nonneg perGood
  have one : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le one
  have wide : 2 ≤ B^A := hB.trans (by simpa using Real.rpow_le_rpow_of_exponent_le one hA)
  obtain ⟨c,nc,norm,retain⟩ := certificate (B^A) wide f deg smooth nr size
  have dg : g.totalDegree = 3 := by simpa only [g,totalDegree,support_map_of_injective f RingOfIntegers.coe_injective] using deg
  have expand := Real.rpow_le_rpow_of_exponent_le one aE
  have bound : ((Ideal.span {c}).absNorm:ℝ) ≤ B^E := by
    rw [← Real.rpow_mul_natCast bp.le] at norm
    exact norm.trans (Real.rpow_le_rpow_of_exponent_le one (by dsimp [E]; nlinarith))
  apply avg f dg smooth (fun j hj ↦ ⟨(size j hj).1,fun v ↦ ((size j hj).2 v).trans expand⟩) c nc bound M nonneg
  intro I hi good
  have mem : I ∈ primeDyad K (B^(9/22:ℝ)) ∧ I.absNorm.Prime := by simpa [degreeOnePrimes] using hi
  let : I.IsMaximal := mem.1.2.1.isMaximal mem.1.1
  let k := 𝓞 K ⧸ I
  let := Ideal.Quotient.field I
  let := Ring.HasFiniteQuotients.finiteQuotient mem.1.1
  let := Fintype.ofFinite k
  let red := Ideal.Quotient.mk I
  have card : Fintype.card k = I.absNorm := by rw [← Nat.card_eq_fintype_card,← Ideal.absNorm_eq_natCard]
  obtain ⟨dh,sh,ir,lines⟩ := retain k red (fun z ↦ good (Ideal.Quotient.eq_zero_iff_mem.mp z))
  have count := perGood k red Ideal.Quotient.mk_surjective (card ▸ mem.2)
    (card ▸ mem.1.2.2.1) (card ▸ mem.1.2.2.2) dh sh ir lines
  simpa only [show RingHom.ker red = I from Ideal.mk_ker,Set.mem_ofPred_eq] using count

abbrev retainedSurface_goodModels (pub : Claim.publishedCounting) :=
  (curveCountingInput_of_published pub).retainedSurface_goodModels

end DimensionGrowth
