/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleVanishingStalkCone

/-! Recover the specialization isomorphisms from vanishing of all cohomology
stalks of the cone. -/
public noncomputable section
open CategoryTheory CategoryTheory.Pretriangulated CategoryTheory.Limits AlgebraicGeometry HomologicalComplex
namespace DimensionGrowth.EtaleNearbyCycles
open EtaleCompactSections ZeroObject
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard
variable {R : Type} [CommRing R] {X U Z : Scheme.{0}} (j : U ⟶ X) (i : Z ⟶ X)
  (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R))
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Z)
local notation "M" => ModuleCat.{0} R
local notation "P" => (Scheme.pointSmallEtale s).sheafFiber (A := M)
local notation "specF" => (single _ (.up ℤ) 0).obj ((arithmeticPullback i M).obj F)

/-- Vanishing of the original cone at a point identifies each nearby stalk
with the corresponding cohomology of the original special coefficients. -/
def nearbyStalkIso_of_vanishing
    (van : ∀ q : ℤ, IsZero ((P).obj ((vanishing j i F).homology q))) (q : ℤ) :
    (P).obj ((specF).homology q) ≅ (P).obj ((nearby j i F).homology q) := by
  have : (P).Additive := (P).additive_of_preserves_binary_products
  let J := (P).mapHomologicalComplex (.up ℤ)
  let a := specialization j i F
  let b := J.map a
  let V := CochainComplex.mappingCone b
  let e := CochainComplex.mappingCone.mapHomologicalComplexIso a (P)
  have vzero (t : ℤ) : IsZero (V.homology t) := by
    let h := (((vanishing j i F).sc t).mapHomologyIso (P)).symm ≪≫ (homologyFunctor M (.up ℤ) t).mapIso e
    exact (van t).of_iso h.symm
  let φ : V ⟶ 0 := 0
  have : QuasiIso φ := ⟨fun t ↦ (quasiIsoAt_iff_isIso_homologyMap φ t).mpr
    ((vzero t).isIso ((homologyFunctor M (.up ℤ) t).map_isZero (isZero_zero _)) (homologyMap φ t))⟩
  have : IsIso (DerivedCategory.Q.map φ) := (DerivedCategory.isIso_Q_map_iff_quasiIso M φ).mpr this
  have zero : IsZero (DerivedCategory.Q.obj V) :=
    (DerivedCategory.Q.map_isZero (isZero_zero _)).of_iso (asIso (DerivedCategory.Q.map φ))
  let T := DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle b)
  have iso : IsIso (DerivedCategory.Q.map b) :=
    (Triangle.isZero₃_iff_isIso₁ T (DerivedCategory.mappingCone_triangle_distinguished b)).mp zero
  have := (DerivedCategory.isIso_Q_map_iff_quasiIso M b).mp iso
  exact (((specF).sc q).mapHomologyIso (P)).symm ≪≫ asIso (homologyMap b q) ≪≫
    ((nearby j i F).sc q).mapHomologyIso (P)

end DimensionGrowth.EtaleNearbyCycles
