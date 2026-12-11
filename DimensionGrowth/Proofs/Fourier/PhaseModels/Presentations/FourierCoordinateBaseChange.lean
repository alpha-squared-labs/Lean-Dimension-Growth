/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierCoordinateIntegral
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierCoordinateComposition

/-! A first coordinate integral with the remaining phase as a parameter.
Compact base change identifies its output before the next integration. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] AddMonoidAlgebra.algebra
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] {D E : Type} [CommRing D] [CommRing E] [Algebra k D] [Algebra k E] (φ : D →ₐ[k] E)
local notation "sp" f:arg => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom f))
local notation "pr" R:arg => Spec.map (CommRingCat.ofHom (Polynomial.C : Polynomial R →+* Polynomial (Polynomial R)))
local notation "m₁" => Polynomial.mapAlgHom φ
local notation "m₂" => Polynomial.mapAlgHom (m₁)
local notation "input" R:arg => coordinateInputAlg k R

/-- Extending the parameters of a coordinate projection is Cartesian. -/
theorem coordinateProjection_baseChange : IsPullback (sp (m₂)) (pr E) (pr D) (sp (m₁)) := by
  let : Algebra (Polynomial D) (Polynomial E) := (m₁).toRingHom.toAlgebra
  exact TauCeti.AlgebraicGeometry.isPullback_SpecMap_polynomial (Polynomial D) (Polynomial E)

private theorem input_comp : (sp (m₂)) ≫ (sp (input D)) = (sp (input E)) ≫ (sp (m₁)) := by
  rw [← Spec.map_comp,← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro a
    change ((Polynomial.C a).map Polynomial.C).map (m₁).toRingHom =
      ((Polynomial.C a).map φ.toRingHom).map Polynomial.C
    simp
  · change ((Polynomial.X : Polynomial D).map Polynomial.C).map (m₁).toRingHom =
      ((Polynomial.X : Polynomial D).map φ.toRingHom).map Polynomial.C
    simp

private theorem pair_map : (m₂) (coordinatePair D) = coordinatePair E := by
  simp [coordinatePair]

variable [Fintype k] (Λ : Type) [CommRing Λ] [Finite Λ] (ψ : AddChar k Λ)
    (B : BigEtaleSite.{0}) (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "P" f:arg => etaleModuleDerivedInverseImagePlus.{0,0} Λ f
local notation "T" s:arg => affineFourierTwist k Λ ψ B o s
local notation "G" R:arg => coordinateIntegrand k Λ ψ B o R
local notation "Cpt" f:arg j:arg => derivedLowerShriek.{0,0} f j Λ
local notation "Dplus" R:arg => DerivedCategory.Plus (EtaleModules.{0,0} Λ (Spec (.of (Polynomial R))))

/-- The one-coordinate kernel and its input commute with any change of the parameter algebra. -/
def coordinateIntegrand_baseChange (K : Dplus D) :
    (P (sp (m₂))).obj ((G D).obj K) ≅ (G E).obj ((P (sp (m₁))).obj K) := by
  let i := (affineFourierTwist_pullback k Λ ψ B o (m₂) (coordinatePair D)).app ((P (sp (input D))).obj K)
  let p := ((etaleModuleDerivedInverseImagePlusCompIsoAny Λ (sp (m₂)) (sp (input D))).app K).symm ≪≫
    eqToIso (by rw [input_comp]) ≪≫ (etaleModuleDerivedInverseImagePlusCompIsoAny Λ (sp (input E)) (sp (m₁))).app K
  exact i ≪≫ eqToIso (by rw [pair_map]; rfl) ≪≫ (T (coordinatePair E)).mapIso p

/-- Compact integration in one coordinate commutes with arbitrary parameter
change, with the original input pulled back to the new affine input line. -/
def coordinateIntegral_baseChange (jc : CompactificationOf (Over.mk (pr D))) (K : Dplus D) :
    (P (sp (m₁))).obj ((Cpt (pr D) jc).obj ((G D).obj K)) ≅
      (Cpt (pr E) (jc.baseChange (coordinateProjection_baseChange φ))).obj ((G E).obj ((P (sp (m₁))).obj K)) :=
  (isoOfIsTorsionPlusι (derivedLowerShriekBaseChangeIso Λ (coordinateProjection_baseChange φ) jc)).app _ ≪≫
    (Cpt (pr E) _).mapIso (coordinateIntegrand_baseChange φ Λ ψ B o K)

end DimensionGrowth.Fourier
