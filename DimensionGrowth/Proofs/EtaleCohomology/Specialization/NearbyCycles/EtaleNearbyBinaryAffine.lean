/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricAffineVanishing
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleNearbyCohomologyBound

/-! SGA 7 I, Exposé I, 4.2(i) for sheaves of bounded binary exponent. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth.EtaleNearbyCycles
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {R : Type} [CommRing R] {U X Z : Scheme.{0}} (j : U ⟶ X) [IsAffineHom j] (i : Z ⟶ X)
    {Ω : Type} [Field Ω] [IsSepClosed Ω] [NeZero (2 : Ω)] (g : U ⟶ Spec (.of Ω)) [LocallyOfFiniteType g]
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)) (a : ℕ) (ann : 2^a • 𝟙 F = 0)
    (n : ℕ) (dim : topologicalKrullDim U ≤ n)

include g ann dim in
/-- For an affine generic map with geometric generic dimension at most n, nearby
cycles of a module sheaf killed by a power of two vanish in degrees above n. -/
theorem nearby_binaryPower_zero (q : ℕ) (high : n < q) :
    IsZero ((nearby j i F).homology q) := by
  apply nearby_zero_of_affine_bound j i F q
  intro W aff le
  let : IsAffine W.left := aff
  let G := (arithmeticPullback j (ModuleCat.{0} R)).obj F
  let H := (arithmeticPullback W.hom (ModuleCat.{0} R)).obj G
  have bound := fourierGeometricAffineVanishing n Ω (Z := W.left) (W.hom ≫ g) (le.trans dim) a
  have annG := coefficientAnnihilator_map (arithmeticPullback j (ModuleCat.{0} R)) ann
  have van := fourierModuleCohomology_zero_of_annihilator (X := W.left) H bound
    (coefficientAnnihilator_map (arithmeticPullback W.hom (ModuleCat.{0} R)) annG) high
  let e := (EtaleSlice.etaleObjectCohomology W G q).toLinearEquiv.toAddEquiv.trans
    (EndpointOrthogonality.geometricModuleDerivedSections H q).addCommGroupIsoToAddEquiv
  exact ModuleCat.isZero_iff_subsingleton.mpr ⟨fun x y ↦ e.injective (van.elim _ _)⟩

end DimensionGrowth.EtaleNearbyCycles
