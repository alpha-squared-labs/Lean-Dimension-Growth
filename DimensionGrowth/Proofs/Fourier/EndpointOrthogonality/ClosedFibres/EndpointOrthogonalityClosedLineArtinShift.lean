/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedLineParameterRestriction
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedLineArtinPoints

/-! The closed-line compact shift with varying residual modules over a finite
geometric parameter scheme, allowing disconnected schemes and nilpotents. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections
attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (K S : Type) [Field K] [IsAlgClosed K] [CommRing S] [Algebra K S]
  [FiniteDimensional K S] (m : ℕ) (unit : (m : K) ≠ 0)
local notation "B" L:arg => Spec (.of L)
local notation "M" => ModuleCat.{0} (ZMod m)
local notation "Lₓ" x:arg => Localization.AtPrime ((x : PrimeSpectrum S).asIdeal)
local notation "t" x:arg => Spec.map (CommRingCat.ofHom (algebraMap S (Lₓ x)))
local notation "ε" x:arg => closedLineArtinBranch_augmentation K S x
local notation "i" x:arg => Spec.map (CommRingCat.ofHom (ε x).toRingHom)
local notation "p" x:arg => closedLineArtinPoint K S x
local notation "π" L:arg => standardCompactLineProjection L
local notation "T" => standardLineProjectiveCompactification K
local notation "W" L:arg => standardLineBaseCompactification K L (T)
local notation "pb" v:arg => arithmeticPullback v M
local notation "H" L:arg d:arg => chartCompactHigherImage (W L) (ZMod m) d
local notation "Φ" s:arg => (Scheme.pointSmallEtale s).sheafFiber (A := M)
variable (G : Sheaf (Spec (.of S)).smallEtaleTopology (ModuleCat.{0} (ZMod m)))
local notation "G₁" x:arg => (pb (t x)).obj G
local notation "F" d:arg => (H S d).obj ((pb (π S)).obj G)
variable (fin : ∀ s : Spec (.of K) ⟶ Spec (.of S),
  Finite (((Scheme.pointSmallEtale s).sheafFiber (A := ModuleCat.{0} (ZMod m))).obj G))

/-- Restricting the actual compact higher image to a geometric branch gives
the compact higher image over its local Artin factor. -/
@[no_expose] def closedLineArtinResidual_stalkComparison (x : PrimeSpectrum S) (d : ℕ) :
    (Φ (p x)).obj (F d) ≅ (Φ (i x)).obj ((H (Lₓ x) d).obj ((pb (π (Lₓ x))).obj (G₁ x))) := by
  have : IsOpenImmersion (t x) := (closedLineArtinBranch_geometry K S x).1
  exact ((arithmeticPullbackStalk (t x) M (i x)).app (F d)).symm ≪≫
    (Φ (i x)).mapIso (closedLineResidual_etaleRestriction K S (Lₓ x) (T) (ZMod m) G d)

include fin in
private theorem branchFinite (x : PrimeSpectrum S) : Finite ((Φ (i x)).obj (G₁ x)) := by
  have := fin (p x)
  exact Finite.of_equiv ((Φ (p x)).obj G) (((arithmeticPullbackStalk (t x) M (i x)).app G).symm.toLinearEquiv.toEquiv)

include unit fin in
/-- All compact higher direct images except the second vanish over every
finite-dimensional geometric parameter algebra. -/
theorem closedLineArtinResidual_higher_off (d : ℕ) (off : d ≠ 2) : IsZero (F d) := by
  have cover : ⋃ x, Set.range (p x) = Set.univ := by
    apply Set.eq_univ_of_forall
    exact fun x ↦ Set.mem_iUnion.mpr ⟨x,default,closedLineArtinPoint_image K S x⟩
  apply (((Scheme.isConservative_pointSmallEtale (closedLineArtinPoint K S) cover).jointlyReflectIsomorphisms M).isZero_iff).mpr
  rintro ⟨_,⟨x⟩⟩
  let := branchFinite K S m G fin x
  exact ((Φ (i x)).map_isZero (closedLineNilResidual_higher_off K (Lₓ x) (ε x)
    (closedLineArtinBranch_nil K S x) m unit (G₁ x) d off)).of_iso (closedLineArtinResidual_stalkComparison K S m G x d)

include unit fin in
/-- The second compact higher image is the residual sheaf, with the module on
each branch allowed to be independently chosen. -/
@[no_expose] def closedLineArtinResidual_higher_top : (F 2) ≅ G := by
  apply closedLineArtinPoint_glue K S
  intro x
  letI := branchFinite K S m G fin x
  exact closedLineArtinResidual_stalkComparison K S m G x 2 ≪≫
    (Φ (i x)).mapIso (closedLineNilResidual_higher_top K (Lₓ x) (ε x)
      (closedLineArtinBranch_nil K S x) m unit (G₁ x)) ≪≫ (arithmeticPullbackStalk (t x) M (i x)).app G

/-- Over the full finite geometric parameter scheme, compact integration of a
free affine coordinate places the given residual sheaf in degree two. -/
@[no_expose] def closedLineArtinResidual_compactShift :
    (chartCompactImage (W S) (ZMod m)).obj ((pb (π S)).obj G) ≅
      (DerivedCategory.Plus.singleFunctor (Sheaf (B S).smallEtaleTopology M) 2).obj G :=
  boundedRightDerived_single (EtaleBaseChange.push (W S).p (ZMod m)) _ 2
    (closedLineArtinResidual_higher_top K S m unit G fin) (closedLineArtinResidual_higher_off K S m unit G fin)

end DimensionGrowth.EndpointOrthogonality
