/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierBlockSuccessor
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierCoordinateStep
public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.Transforms.FourierCleanIsoTransport
public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierSpaceCoordinates

/-! The affine vector integral and the transport of its input and phase along
polynomial coordinate changes. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] AddMonoidAlgebra.algebra
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "V" n:arg R:arg => MvPolynomial (Fin n) R
local notation "W" n:arg R:arg => V n (V n R)
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom f))
local notation "P" Λ:arg f:arg => etaleModuleDerivedInverseImagePlus.{0,0} Λ f

variable (k : Type) [Field k] (R : Type) [CommRing R] [Algebra k R] (m : ℕ)

/-- The input projection of the polynomial product, contravariantly. -/
@[expose] def blockInput : V m R →ₐ[k] W m R :=
  MvPolynomial.mapAlgHom (IsScalarTower.toAlgHom k R (V m R))

/-- Moving the first frequency into the parameter ring is defined over k. -/
@[expose] def blockPlaneAlgEquiv : Polynomial (W m R) ≃ₐ[k] W m (Polynomial R) :=
  AlgEquiv.ofCommutes (blockPlaneEquiv R m) (fun a => by
    change (blockPlaneEquiv R m) (Polynomial.C (MvPolynomial.C (MvPolynomial.C (algebraMap k R a)))) =
      MvPolynomial.C (MvPolynomial.C (Polynomial.C (algebraMap k R a)))
    simp)

/-- Splitting the first pair is defined over the original field. -/
@[expose] def blockSuccessorAlgEquiv : W (m+1) R ≃ₐ[k] Polynomial (Polynomial (W m R)) :=
  AlgEquiv.ofCommutes (blockSuccessorEquiv R m) (fun a => by
    change (blockSuccessorEquiv R m) (MvPolynomial.C (MvPolynomial.C (algebraMap k R a))) =
      Polynomial.C (Polynomial.C (MvPolynomial.C (MvPolynomial.C (algebraMap k R a))))
    rw [blockSuccessorEquiv_C]
    simp [MvPolynomial.finSuccEquiv_apply])

/-- The normality hypothesis for iterated coordinate integration survives
adjoining a finite set of coordinates. -/
theorem block_normal [IsDomain R] [IsIntegrallyClosed R] : IsIntegrallyClosed (V m R) := by
  induction m with
  | zero => exact IsIntegrallyClosed.of_equiv (MvPolynomial.isEmptyRingEquiv R (Fin 0)).symm
  | succ m ih => exact IsIntegrallyClosed.of_equiv (MvPolynomial.finSuccEquiv R m).symm.toRingEquiv

theorem block_countable [Countable R] : Countable (V m R) := by
  induction m with
  | zero => exact (MvPolynomial.isEmptyRingEquiv R (Fin 0)).injective.countable
  | succ m ih =>
    have : Countable (Polynomial (V m R)) := Cardinal.mk_le_aleph0_iff.mp
      (Polynomial.cardinalMk_le_max.trans (max_le Cardinal.mk_le_aleph0 le_rfl))
    exact (MvPolynomial.finSuccEquiv R m).injective.countable

variable [Fintype k] (Λ : Type) [CommRing Λ] [Finite Λ] (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "T" s:arg => affineFourierTwist k Λ ψ B o s

/-- The unshifted vector integrand in the double polynomial model. -/
@[expose] def blockIntegrand :=
  (P Λ (sp (blockInput k R m))) ⋙ T (blockPair R m)

section Transport
variable {A A' C C' : Type} [CommRing A] [CommRing A'] [CommRing C] [CommRing C']
    [Algebra k A] [Algebra k A'] [Algebra k C] [Algebra k C']
    (f : A →ₐ[k] C) (e : C →ₐ[k] C') (d : A →ₐ[k] A') (g : A' →ₐ[k] C')

/-- In a commuting square of affine coordinates, the input pulls back along
the input map and the phase is evaluated in the new coordinates. -/
def affineIntegrand_transport (sq : e.toRingHom.comp f.toRingHom = g.toRingHom.comp d.toRingHom)
    (s : C) (t : C') (st : e s = t)
    (K : DerivedCategory.Plus (EtaleModules.{0,0} Λ (Spec (.of A)))) :
    (P Λ (sp e)).obj ((T s).obj ((P Λ (sp f)).obj K)) ≅
      (T t).obj ((P Λ (sp g)).obj ((P Λ (sp d)).obj K)) := by
  have fac : (sp e) ≫ (sp f) = (sp g) ≫ (sp d) := by
    rw [← Spec.map_comp,← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext sq)
  let p := ((etaleModuleDerivedInverseImagePlusCompIsoAny Λ (sp e) (sp f)).app K).symm ≪≫
    eqToIso (by rw [fac]) ≪≫ (etaleModuleDerivedInverseImagePlusCompIsoAny Λ (sp g) (sp d)).app K
  exact (affineFourierTwist_pullback k Λ ψ B o e s).app _ ≪≫ eqToIso (by rw [st]; rfl) ≪≫ (T t).mapIso p

end Transport
end DimensionGrowth.Fourier
