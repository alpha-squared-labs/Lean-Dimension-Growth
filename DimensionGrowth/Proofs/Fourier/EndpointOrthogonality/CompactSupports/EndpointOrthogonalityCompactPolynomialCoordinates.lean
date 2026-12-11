/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactImageComposition
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedParameterLineShift

/-! Transport of polynomial compact images through coordinate isomorphisms,
including the zero-variable case. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleBaseChange
attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y B : Scheme.{0}} {u : X ⟶ B} {v : Y ⟶ B}
    (C : TauCeti.Compactification u) (s : Y ⟶ X) [IsIso s] (w : s ≫ u = v)
    (Λ : Type) [CommRing Λ]
local notation "M" => ModuleCat.{0} Λ

/-- Changing the coordinates of the affine interior preserves the compact
image of a pulled-back base sheaf, on the transported proper model. -/
@[no_expose] def compactInteriorPullbackImage (G : CategoryTheory.Sheaf B.smallEtaleTopology M) :
    (chartCompactImage (C.precomp s w) Λ).obj ((arithmeticPullback v M).obj G) ≅
      (chartCompactImage C Λ).obj ((arithmeticPullback u M).obj G) := by
  let F := (arithmeticPullback u M).obj G
  let e := eqToIso (congrArg (fun f ↦ (arithmeticPullback f M).obj G) w.symm) ≪≫
    (arithmeticPullbackComp M s u).app G
  exact (relativeImage C.p Λ).mapIso ((extensionByZero (C.precomp s w).j Λ).mapIso e ≪≫
    (compactInteriorIso C s w Λ F).symm)

variable (A : Type) [CommRing A]
local notation "P" d:arg => Poly A d
local notation "π" d:arg => Spec.map (CommRingCat.ofHom (MvPolynomial.C : A →+* P d))
local notation "e₀" => MvPolynomial.isEmptyAlgEquiv A (Fin 0)
local notation "B₀" => Spec (.of A)
theorem polynomialZeroProjection_isIso : IsIso (π 0) := by
  have h : (MvPolynomial.C : A →+* P 0) = (e₀).symm.toRingHom := RingHom.ext (e₀).symm.commutes
  rw [h]
  have : IsIso (CommRingCat.ofHom (e₀).symm.toRingHom) := (ConcreteCategory.isIso_iff_bijective _).mpr (e₀).symm.bijective
  infer_instance

/-- The empty set of free coordinates contributes in degree zero. -/
def zeroCoordinateModel : TauCeti.Compactification (π 0) := by
  let j := (π 0)
  have : IsIso j := polynomialZeroProjection_isIso A
  exact TauCeti.Compactification.ofHom j (𝟙 (B₀)) (Category.comp_id j)

@[no_expose] def zeroCoordinateCompactImage (G : CategoryTheory.Sheaf (B₀).smallEtaleTopology M) :
    (chartCompactImage (zeroCoordinateModel A) Λ).obj ((arithmeticPullback (π 0) M).obj G) ≅
      (DerivedCategory.Plus.singleFunctor _ 0).obj G := by
  let j := (π 0)
  have : IsIso j := polynomialZeroProjection_isIso A
  have empty := extensionByZeroCounit_isIso_of_boundary j G (fun x hx ↦ (hx (j.surjective x)).elim)
  let ext := (extensionByZero j Λ).mapIso ((arithmeticPullbackOpenRestriction M j).app G) ≪≫
    asIso ((extensionByZeroAdjunction j).counit.app G)
  let F := (extensionByZero j Λ).obj ((arithmeticPullback j M).obj G)
  let p := 𝟙 (B₀)
  let h := (Functor.sheafPushforwardContinuousId' (thickeningSiteId (B₀)) M _).app F
  apply boundedRightDerived_single (push p Λ) F 0 ((push p Λ).rightDerivedZeroIsoSelf.app F ≪≫ h ≪≫ ext)
  intro d hd
  cases d with
  | zero => exact (hd rfl).elim
  | succ n => exact finite_higherDirectImage_zero p Λ F n

variable (d : ℕ)
local notation "θ" => (MvPolynomial.finSuccEquiv A d).symm

/-- The change of affine coordinates which makes the next free coordinate a polynomial variable. -/
def polynomialSuccInterior : Spec (.of (P (d+1))) ⟶ Spec (.of (Polynomial (P d))) :=
  Spec.map (CommRingCat.ofHom (θ).toRingHom)

instance : IsIso (polynomialSuccInterior A d) := by
  have : IsIso (CommRingCat.ofHom (θ).toRingHom) := (ConcreteCategory.isIso_iff_bijective _).mpr (θ).bijective
  exact inferInstanceAs (IsIso (Spec.map (CommRingCat.ofHom (θ).toRingHom)))

theorem polynomialSuccInterior_over :
    polynomialSuccInterior A d ≫ standardCompactLineProjection (P d) ≫ (π d) = (π (d+1)) := by
  change Spec.map _ ≫ Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp,← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (θ).commutes))

end DimensionGrowth.EndpointOrthogonality
