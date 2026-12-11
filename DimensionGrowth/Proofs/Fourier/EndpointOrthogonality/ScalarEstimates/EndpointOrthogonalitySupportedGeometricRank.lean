/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.LocalSystems.EndpointOrthogonalityGeometricModuleOnParameterCut
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.EndpointOrthogonalitySupportedOpenCompactModules

/-! Comparison with the geometric rank for a phase described on a
possibly nonreduced affine presentation of its locally closed support. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.EndpointOrthogonality
open EtaleLinearHom EtaleCompactSections FourierConstructibleCurve EllipticArtinSchreier
open ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n : ℕ} (S : Set (Vec (Alg k) n))
    (P : Poly (Alg k) n) (cx : ∃ b, complexity S b) (pt : S.Nonempty)
variable {X : Scheme.{0}} (g : X ⟶ Spec (.of (Alg k))) (i : (Spec (.of (fourierComponentRing S))) ⟶ X) [IsClosedImmersion i]
    (baseMap : i ≫ g = Spec.algebraMap (Alg k) (fourierComponentRing S)) (O : X.Opens) (inside : O.1 ⊆ Set.range i)
    (points : ∀ z : zeroLocus (Alg k) (vanishingIdeal (Alg k) S), i (affinePoint S z) ∈ O ↔ z.val ∈ S)
    (T : ℕᵒᵖ ⥤ ModSheaf X (Integral k))
    (phase :
      letI : Nontrivial (fourierComponentRing S) := (evaluation S ⟨_,zeroLocus_vanishingIdeal_le S pt.choose_spec⟩).toRingHom.domain_nontrivial
      letI := ((algebraMap (Alg k) (fourierComponentRing S)).comp (algebraMap k (Alg k))).toAlgebra
      T ⋙ arithmeticPullback i (ModuleCat.{0} (Integral k)) ≅
        fourierIntegralLevelDiagram (k := k) (Ideal.Quotient.mk (vanishingIdeal (Alg k) S) P))

include baseMap inside points phase in
/-- Whenever the actual reduced closure embeds in the presentation and
contains the whole open, the chart's masked diagram computes the geometric
polynomial compact module on any prescribed compactification. -/
theorem supportedGeometricRank (C : TauCeti.Compactification g) [QuasiCompact (i ≫ C.j)]
    (curves : Stacks.EtaleCohomology.ProperBaseChangeOverAlgClosed.{0,0})
    (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (d : ℕ) :
    Nonempty ((ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj
      (limit ((T ⋙ parameterOpenCut O (Integral k)) ⋙ fourierCompactModuleFunctor C.j (Integral k) d)) ≅
      geometricPolynomialCompactModule S P cx odd ι ψ d) := by
  letI : Nontrivial (fourierComponentRing S) := (evaluation S ⟨_,zeroLocus_vanishingIdeal_le S pt.choose_spec⟩).toRingHom.domain_nontrivial
  letI := ((algebraMap (Alg k) (fourierComponentRing S)).comp (algebraMap k (Alg k))).toAlgebra
  let u := i ≫ C.j
  let D : TauCeti.Compactification (Spec.algebraMap (Alg k) (fourierComponentRing S)) :=
    TauCeti.Compactification.ofHom u.toImage (u.imageι ≫ C.p) (by
      rw [←Category.assoc,u.toImage_imageι]
      exact (Category.assoc i C.j C.p).trans ((congrArg (i ≫ ·) C.obj.ι_π).trans baseMap))
  let b := supportedOpenCompactModules i C.j O inside T d
  let c := Functor.isoWhiskerRight (Functor.isoWhiskerRight phase (parameterOpenCut (i ⁻¹ᵁ O) (Integral k)))
    (fourierCompactModuleFunctor u.toImage (Integral k) d)
  let e := (geometricModule_onParameterCut S P cx pt (i ⁻¹ᵁ O) points D curves odd ι ψ d).some
  exact ⟨(ModuleCat.extendScalars (specialize k ι ψ)).mapIso (lim.mapIso (b ≪≫ c)) ≪≫ e.symm⟩

end DimensionGrowth.EndpointOrthogonality
