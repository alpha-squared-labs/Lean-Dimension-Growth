/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalAxisAffineImage
public import Mathlib.AlgebraicGeometry.AffineSpace

/-! Geometric hypotheses for the top compact group of the full additive
cover on each original high-dimensional Fourier chart. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth
open ArtinSchreierTwist EtaleCompactSections

theorem phaseProjection_polynomialSmooth (K : Type) [Field K] (e : ℕ) :
    SmoothOfRelativeDimension e (Spec.algebraMap K (Poly K e)) := by
  apply (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension e)).mpr
  apply RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso
  change RingHom.IsStandardSmoothOfRelativeDimension e (algebraMap K (Poly K e))
  rw [RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  infer_instance

theorem affineMorphism_hasCompactification {K S : Type} [Field K] [CommRing S] (p : Spec (.of S) ⟶ Spec (.of K))
    [LocallyOfFiniteType p] : Nonempty (TauCeti.Compactification p) := by
  let φ := (Spec.preimage p).hom
  let := φ.toAlgebra
  have eq : Spec.algebraMap K S = p := Spec.map_preimage p
  have : LocallyOfFiniteType (Spec.algebraMap K S) := eq ▸ inferInstance
  have : Algebra.FiniteType K S := RingHom.finiteType_algebraMap.mp (HasRingHomProperty.Spec_iff.mp this)
  exact eq ▸ finiteTypeAffine_hasCompactification K S

/-- These are the smoothness, irreducibility and Noetherian hypotheses of
Stacks' geometric top-degree computation, for the actual full cover on a chart.
The structure map is the composite of the two étale maps and the target open. -/
theorem FourierPhaseProjectionChartData.smoothCover {k : Type} [Field k] [Fintype k] {n e N : ℕ}
    {S C : Set (Vec (Alg k) n)} {P : Poly (Alg k) n} {prime : (vanishingIdeal (Alg k) C).IsPrime}
    {y : Fin e → Poly (Alg k) n} {t : Fin e} {g : Poly (Alg k) e}
    (chart : FourierPhaseProjectionChartData S C P e N prime y t g) :
    let K := Alg k
    let A := fourierComponentRing C
    let q := Ideal.Quotient.mkₐ K (vanishingIdeal K C)
    let φ := (aeval (R := K) (q ∘ y)).toRingHom
    let R := Localization.Away g
    let B := Localization.Away (φ g)
    let v := Spec.map (CommRingCat.ofHom (IsLocalization.Away.map R B φ g))
    let W := Cover k (algebraMap A B (q P))
    let p := Spec.algebraMap B W ≫ v ≫ Spec.algebraMap (Poly K e) R ≫ Spec.algebraMap K (Poly K e)
    SmoothOfRelativeDimension e p ∧ IrreducibleSpace (Spec (.of W)) ∧
      TopologicalSpace.NoetherianSpace (Spec (.of W)) ∧ Nonempty (TauCeti.Compactification p) := by
  intro K A q φ R B v W p
  obtain ⟨_,_,_,_,_,_,_,nonzero,_,et,_,_,domain⟩ := chart
  have := prime
  have : IsDomain A := inferInstanceAs (IsDomain (_ ⧸ vanishingIdeal K C))
  have : IsDomain B := IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors nonzero)
  let := ((algebraMap A B).comp ((algebraMap K A).comp (algebraMap k K))).toAlgebra
  have : Etale (Spec.algebraMap B W) := (siteObject k (algebraMap A B (q P)) (finiteEtale_fibre k B _).1).prop
  have : Etale v := et
  have : IsOpenImmersion (Spec.algebraMap (Poly K e) R) := IsOpenImmersion.of_isLocalization g
  have := phaseProjection_polynomialSmooth K e
  have h (T U : Scheme) (a : T ⟶ U) (b : U ⟶ Spec (.of K)) [SmoothOfRelativeDimension 0 a]
      [SmoothOfRelativeDimension e b] : SmoothOfRelativeDimension e (a ≫ b) := by
    exact Eq.mp (congrArg (fun d ↦ SmoothOfRelativeDimension d (a ≫ b)) (Nat.zero_add e))
      (inferInstanceAs (SmoothOfRelativeDimension (0+e) (a ≫ b)))
  have := h _ _ (Spec.algebraMap (Poly K e) R) (Spec.algebraMap K (Poly K e))
  have := h _ _ v (Spec.algebraMap (Poly K e) R ≫ Spec.algebraMap K (Poly K e))
  have smooth := h _ _ (Spec.algebraMap B W) (v ≫ Spec.algebraMap (Poly K e) R ≫ Spec.algebraMap K (Poly K e))
  have : Smooth p := SmoothOfRelativeDimension.smooth e p
  have := LocallyOfFiniteType.isLocallyNoetherian p
  have : IsDomain W := domain
  exact ⟨smooth,inferInstance,inferInstance,affineMorphism_hasCompactification p⟩

end DimensionGrowth
