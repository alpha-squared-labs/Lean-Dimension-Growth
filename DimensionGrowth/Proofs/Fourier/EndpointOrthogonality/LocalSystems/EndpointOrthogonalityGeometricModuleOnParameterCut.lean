/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityOpenGeometricRank
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityParameterOpenCut

/-! Recover the original geometric polynomial compact module from the
parameter cut on a prescribed compactification of its reduced closure. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial Topology
namespace DimensionGrowth.EndpointOrthogonality
open EtaleLinearHom EtaleCompactSections FourierConstructibleCurve EllipticArtinSchreier
open ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] {n : ℕ} (S : Set (Vec (Alg k) n))
    (P : Poly (Alg k) n) (cx : ∃ b, complexity S b) (pt : S.Nonempty)
variable (O : (Spec (.of (fourierComponentRing S))).Opens)
    (points : ∀ x : zeroLocus (Alg k) (vanishingIdeal (Alg k) S), affinePoint S x ∈ O ↔ x.val ∈ S)

include points in
/-- An actual open on the reduced support with exactly the prescribed
coordinate points agrees on the whole spectrum with the constructible cut. -/
theorem geometricModule_openLocus : (polynomialConstructibleModel S P cx pt).locus = O.1 := by
  have co : IsConstructible O.1 := (TopologicalSpace.NoetherianSpace.isCompact _).isConstructible O.isOpen
  exact Set.Subset.antisymm
    (fourierSchemeDomain_subset_of_closedPoints S (polynomialConstructibleModel S P cx pt).constructible co
      (fun x hx ↦ (points x).mpr (((polynomialConstructibleModel S P cx pt).membership x).mp hx)))
    (fourierSchemeDomain_subset_of_closedPoints S co (polynomialConstructibleModel S P cx pt).constructible
      (fun x hx ↦ ((polynomialConstructibleModel S P cx pt).membership x).mpr ((points x).mp hx)))

include points in
/-- This computes the module in the geometric rank definition, including
the low-dimensional branch, using the given open cut on the reduced ring. -/
theorem geometricModule_onParameterCut
    (C : TauCeti.Compactification (Spec.algebraMap (Alg k) (fourierComponentRing S)))
    (curves : Stacks.EtaleCohomology.ProperBaseChangeOverAlgClosed.{0,0})
    (odd : ringChar k ≠ 2) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (d : ℕ) :
    letI : Nontrivial (fourierComponentRing S) := (evaluation S ⟨_,zeroLocus_vanishingIdeal_le S pt.choose_spec⟩).toRingHom.domain_nontrivial
    letI := ((algebraMap (Alg k) (fourierComponentRing S)).comp (algebraMap k (Alg k))).toAlgebra
    Nonempty (geometricPolynomialCompactModule S P cx odd ι ψ d ≅ (ModuleCat.extendScalars.{0,0,0} (specialize k ι ψ)).obj
      (limit ((fourierIntegralLevelDiagram (k := k) (Ideal.Quotient.mk (vanishingIdeal (Alg k) S) P) ⋙
        parameterOpenCut O (Integral k)) ⋙ fourierCompactModuleFunctor C.j (Integral k) d))) := by
  classical
  letI : Nontrivial (fourierComponentRing S) := (evaluation S ⟨_,zeroLocus_vanishingIdeal_le S pt.choose_spec⟩).toRingHom.domain_nontrivial
  letI := ((algebraMap (Alg k) (fourierComponentRing S)).comp (algebraMap k (Alg k))).toAlgebra
  let T := fourierIntegralLevelDiagram (k := k) (Ideal.Quotient.mk (vanishingIdeal (Alg k) S) P)
  have loc := geometricModule_openLocus S P cx pt O points
  have ho : IsOpen (polynomialConstructibleModel S P cx pt).locus := loc.symm ▸ O.isOpen
  have eqO : (polynomialConstructibleModel S P cx pt).interiorOpen = O := TopologicalSpace.Opens.ext (ho.interior_eq.trans loc)
  subst O
  let j := (polynomialConstructibleModel S P cx pt).interiorOpen.ι
  let D := TauCeti.Compactification.ofHom (j ≫ C.j) C.p (by rw [Category.assoc,C.obj.ι_π])
  obtain ⟨lowModel,highModel⟩ := (polynomialConstructibleModel S P cx pt).geometricOpenModels_agree ho curves D odd ι ψ d
  have e : Nonempty (geometricPolynomialCompactModule S P cx odd ι ψ d ≅ (polynomialConstructibleModel S P cx pt).openModelCompactModule D ι ψ d) := by
    by_cases low : affineDim S ≤ 1
    · rw [geometricPolynomialCompactModule,dite_eq_left pt,dite_eq_left low,
        Subsingleton.elim (polynomialOpenModel S P cx pt low) ((polynomialConstructibleModel S P cx pt).toOpenPhaseModel ho)]
      exact lowModel
    · rw [geometricPolynomialCompactModule,dite_eq_left pt,dite_eq_right low]
      exact highModel
  let b := Functor.isoWhiskerRight (arithmeticPullbackOpenRestriction (ModuleCat.{0} (Integral k)) j).symm
    (fourierCompactModuleFunctor (j ≫ C.j) (Integral k) d)
  let c := Functor.isoWhiskerRight (compactOpenExtensionComp j C.j (Integral k)).symm
    (fourierModuleCohomologyFunctor _ (Integral k) d)
  let cmp := b ≪≫ Functor.isoWhiskerLeft (arithmeticPullback j (ModuleCat.{0} (Integral k))) c
  exact ⟨e.some ≪≫ (ModuleCat.extendScalars (specialize k ι ψ)).mapIso (lim.mapIso (Functor.isoWhiskerLeft T cmp))⟩

end DimensionGrowth.EndpointOrthogonality
