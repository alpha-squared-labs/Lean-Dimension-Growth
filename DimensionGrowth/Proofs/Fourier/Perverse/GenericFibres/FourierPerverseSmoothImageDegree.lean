/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.Stratification.FourierPerverseStratumPrimeToCovers
import all DimensionGrowth.Proofs.Fourier.Perverse.AffineGeometry.FourierPerverseStratifiedBoundary
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactificationIndependence.Independence

/-! In a fixed source dimension range, ordinary direct-image finiteness
of the residue unit implies the same degree for all residue local systems. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
  Stacks.EtaleCohomology.ExtensionTorsor
namespace DimensionGrowth.Fourier
attribute [local instance] moduleCat_hasLimitsOfSize HasDerivedCategory.standard
  hasSheafify_over_etaleModules_locallyConstantSections
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable (k : Type) [Field k] {A : Type} [CommRing A] [IsNoetherianRing A]
  (p : Spec (.of A) ⟶ Spec (.of k)) (ℓ : ℕ) [Fact ℓ.Prime]
local notation "Λ" => ZMod ℓ
local notation "Y" => Spec (.of A)
local notation "D" f:arg => etaleModuleDirectImage.{0,0} (Λ) f
local notation "E" T:arg => unitSheaf (X := T) ℓ

/-- Finiteness for all smooth integral sources of dimension at most cap over
this affine target in a fixed degree. The source maps may have positive-dimensional fibres. -/
@[expose] def SmoothResidueImageDegree (cap q : ℕ) : Prop :=
  ∀ {S : Scheme.{0}} [IsIntegral S] [IsNoetherian S] (f : S ⟶ (Y)) [IsSeparated f]
    (n : ℕ) [SmoothOfRelativeDimension n (f ≫ p)], n ≤ cap →
    IsConstructibleEtaleModule (Λ) (((D f).rightDerived q).obj (E S))

/-- Degree zero is unconditional. Normalize the closure of the smooth source
in a Nagata compactification and push the unit forward by its proper map. -/
theorem smoothResidueImageDegree_zero [LocallyOfFiniteType p] (cap : ℕ) :
    SmoothResidueImageDegree k p ℓ cap 0 := by
  intro S _ _ f _ n _ _
  have : Smooth (f ≫ p) := SmoothOfRelativeDimension.smooth n _
  have : IsNormal (Spec (.of k)) := isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed _)
  have : IsNormal S := isNormal_of_smooth (f ≫ p)
  have : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f p
  let J : CompactificationOf (Over.mk f) := IsCofiltered.nonempty.some
  have c := normalStratum_properDirect k ℓ (J.toBase ≫ p) J.toBase (show S ⟶ _ from J.immersion)
  have eq : J.immersion ≫ J.toBase = f := J.immersion_toBase
  rw [eq] at c
  exact (IsConstructibleEtaleModule (Λ)).prop_of_iso ((D f).rightDerivedZeroIsoSelf.app (E S)).symm c

/-- The same degree for arbitrary finite residue local systems follows from
the residue-unit assertion on smooth integral sources of the same dimension. -/
theorem smoothResidueImageDegree_lisse (cap q : ℕ) (finite : SmoothResidueImageDegree k p ℓ cap q)
    {S : Scheme.{0}} [IsIntegral S] [IsNoetherian S] (f : S ⟶ (Y)) [IsSeparated f]
    (n : ℕ) [SmoothOfRelativeDimension n (f ≫ p)] (hn : n ≤ cap)
    (L : EtaleModules.{0,0} (Λ) S)
    (loc : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (Λ) S.smallEtaleTopology L) :
    IsConstructibleEtaleModule (Λ) (((D f).rightDerived q).obj L) := by
  apply lisseResidue_directImage_of_primeToCovers ℓ f q _ L loc
  intro T v _ _ _ d _ _
  have : IsNormal (Spec (.of k)) := isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed _)
  have : Smooth (f ≫ p) := SmoothOfRelativeDimension.smooth n _
  have : IsNormal S := isNormal_of_smooth (f ≫ p)
  have : IsNormal T := isNormal_of_smooth v
  have : IsLocallyNoetherian S := IsNoetherian.toIsLocallyNoetherian
  have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian v
  have : CompactSpace T := QuasiCompact.compactSpace_of_compactSpace v
  have : IsNoetherian T := ⟨⟩
  have : IsIntegral T := Stacks.Chow.isIntegral_of_connectedSpace_of_isNormal
  have : SmoothOfRelativeDimension n ((v ≫ f) ≫ p) := by rw [Category.assoc,← zero_add n]; infer_instance
  exact finite (v ≫ f) n hn

end DimensionGrowth.Fourier
