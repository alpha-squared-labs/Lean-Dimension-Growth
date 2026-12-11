/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleFieldGeometricSections
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleGeometricCohomologyVanishing
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleAcyclicResolutionComparison
/-! Cohomological continuity on the affine geometric fibre in every degree,
for arbitrary module sheaves over a commutative coefficient ring. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits ZeroObject AlgebraicGeometry Opposite HomologicalComplex TauCeti.CategoryTheory
open DimensionGrowth.EtaleCompactSections DimensionGrowth.EtaleCech
namespace DimensionGrowth.EtaleField
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {R : Type} [CommRing R]
variable (K : Type) [Field K] {X : Scheme.{0}} [IsAffine X] (f : X ⟶ Spec (CommRingCat.of K))
local notation "M" => ModuleCat.{0} R
local notation "Φ" => Scheme.pointSmallEtale (Spec.map (CommRingCat.ofHom (algebraMap K (SeparableClosure K))))
local notation "Y" => (geometricFibreCone K f).pt
local notation "s" => (etaleGaloisCone K f).pt.hom
local notation "sec" => (sheafSections (Y).smallEtaleTopology M).obj (op (baseObject (Y)))
local notation "π" => EtaleBaseChange.push f R
/-- The stalk of the higher direct image computes cohomology after geometric
base change; the comparison is natural in the coefficient sheaf. -/
@[no_expose] def geometricHigherSections (q : ℕ) :
    (π).rightDerived q ⋙ (Φ).sheafFiber ≅ arithmeticPullback (s) M ⋙ (sec).rightDerived q := by
  have : IsAffine (Y) := by
    change IsAffine (pullback (Spec.map (CommRingCat.ofHom (algebraMap K (SeparableClosure K)))) f)
    infer_instance
  have := EtaleNearbyCycles.pullback_finiteLimits (R := R) (s)
  have : ((Φ).sheafFiber (A := M)).Additive := (Φ).sheafFiber.additive_of_preserves_binary_products
  refine EtaleBaseChange.DerivedComparison.isoOfAcyclicResolutions (π) (Φ).sheafFiber
    (arithmeticPullback (s) M) (sec) (geometricSectionsNat K f) ?_ q
  intro A I J u h
  let P := affineCechAcyclic (Z := Y) R
  have : IsAffine (etaleGaloisCone K f).pt.left := inferInstanceAs (IsAffine (Y))
  exact EtaleBaseChange.map_quasiIso_on_acyclicClass (sec) P
    (affineCechAcyclic_injective R 0) (fun _ _ a b ↦ affineCechAcyclic_biprod _ _ a b)
    (fun S hs h₁ h₂ ↦ affineCechAcyclic_quotient S hs h₁ h₂)
    (fun S hs h₁ _ ↦ affineCech_sections_shortExact S hs h₁) u
    (fun n ↦ geometricFibre_affineCechAcyclic K f (I.cocomplex.X n))
    (fun n ↦ affineCechAcyclic_injective R (J.cocomplex.X n))

/-- Cohomology over the separable closure as a filtered colimit with finite
Galois layers indexed by inclusion and restriction transition maps. -/
@[no_expose] def finiteGaloisGeometricCohomology
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) (q : ℕ) :
    colimit (finiteGaloisCohomologyDiagram K f F q) ≅
      ((sec).rightDerived q).obj ((arithmeticPullback (s) M).obj F) :=
  (finiteGaloisCohomologyColimit K f F q).symm ≪≫ (geometricHigherSections K f q).app F

end DimensionGrowth.EtaleField
