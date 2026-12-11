/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedEndpointProjectiveImage
public import Mathlib.RingTheory.Localization.Away.AdjoinRoot

/-! The original incidence parameter is of finite type over its specified
geometric coefficient field. On its residual torsor one may compare the
ordinary higher stalks at every geometric point. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleBaseChange ArtinSchreierTwist
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The equations and the original invertibility mask give a finite type
parameter over the geometric field, even if the quotient is nonreduced. -/
theorem chartParameter_locallyOfFiniteType {K : Type} [Field K] {e : ℕ} (D : Chart K e) :
    LocallyOfFiniteType (Spec.map (CommRingCat.ofHom ((chartMap D).comp MvPolynomial.C))) := by
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
  change ((chartMap D).comp MvPolynomial.C).FiniteType
  apply RingHom.FiniteType.comp
  · exact (RingHom.finiteType_algebraMap.mpr (inferInstance :
      Algebra.FiniteType (Poly K e ⧸ chartEquations D) (chartRing D))).comp
        (RingHom.FiniteType.of_surjective _ Ideal.Quotient.mk_surjective)
  · exact RingHom.finiteType_algebraMap.mpr (inferInstance : Algebra.FiniteType K (Poly K e))

variable {k A Λ : Type} [Field k] [Fintype k] [CommRing A] [Algebra k A] [Nontrivial A]
    [CommRing Λ] (r : A) (et : Algebra.Etale A (Cover k r)) (ψ : AddChar k Λ)
local notation "B" => Spec (.of A)
local notation "M" => ModuleCat.{0} Λ
local notation "P" => siteObject k r et
local notation "G" => characterSheaf r et ψ
variable {X : Scheme.{0}} (f : X ⟶ Spec (.of A))
local notation "C" => (constantSheaf X.smallEtaleTopology M).obj (ModuleCat.of Λ Λ)

/-- At any separably closed geometric point, the actual higher pushforwards
with the pulled-back residual character and with constant coefficients have
isomorphic module stalks. -/
theorem residualCover_ordinaryHigher_stalk (d : ℕ) {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ B) : Nonempty ((Scheme.pointSmallEtale s).sheafFiber.obj
      (((push f Λ).rightDerived d).obj ((arithmeticPullback f M).obj (G))) ≅
      (Scheme.pointSmallEtale s).sheafFiber.obj (((push f Λ).rightDerived d).obj (C))) := by
  obtain ⟨point,hb⟩ := cover_surjective r et (s default)
  obtain ⟨w,eq,_⟩ := Scheme.exists_fac_of_etale_of_isSepClosed (P).hom s point hb
  let a := arithmeticPointStalkIso («A» := M) w (P).hom s eq
  exact ⟨(a.app _).symm ≪≫ (Scheme.pointSmallEtale w).sheafFiber.mapIso
    (residualCover_ordinaryHigher (f := f) r et ψ d) ≪≫ a.app _⟩

end DimensionGrowth.EndpointOrthogonality
