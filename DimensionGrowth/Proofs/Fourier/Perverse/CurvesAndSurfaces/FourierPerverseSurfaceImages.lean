/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.GenericFibres.FourierPerverseSmoothImageInduction
public import DimensionGrowth.Proofs.Fourier.Perverse.GenericFibres.FourierPerverseProperAlterationModel
public import DimensionGrowth.Proofs.Fourier.Perverse.Stratification.FourierPerverseLisseImagePrecision

/-! Ordinary direct-image finiteness in the dimension range supplied by
regular alterations. Lipman's theorem supplies all the surface cases. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory Stacks.EtaleCohomology Stacks.EtaleCohomology.ExtensionTorsor
namespace DimensionGrowth.Fourier
attribute [local instance] moduleCat_hasLimitsOfSize HasDerivedCategory.standard
  hasSheafify_over_etaleModules_locallyConstantSections
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable (k : Type) [Field k] [IsAlgClosed k] {A : Type} [CommRing A] [IsNoetherianRing A]
  (p : Spec (.of A) ⟶ Spec (.of k)) [LocallyOfFiniteType p] (ℓ : ℕ) [Fact ℓ.Prime]
  (hi : IsUnit (ℓ : k))
local notation "Y" => Spec (.of A)

include hi in
/-- For a finite type affine base, only its proper normal integral models
of dimension above two require a regular alteration hypothesis. The conclusion
covers ordinary direct images in every degree from all smooth integral sources
of dimension at most cap. -/
theorem smoothResidueImageDegree_of_regularAlterations (cap : ℕ)
    (alt : ∀ {X : Scheme.{0}} [IsIntegral X] [IsNormal X] [IsNoetherian X] (π : X ⟶ (Y))
      [IsProper π], 2 < topologicalKrullDim X → topologicalKrullDim X ≤ cap → HasRegularAlteration X)
    (q : ℕ) : SmoothResidueImageDegree k p ℓ cap q := by
  refine smoothResidueImageDegree_of_finiteModels k p ℓ hi cap ?_ q
  intro S _ _ f _ n _ hn
  have : Smooth (f ≫ p) := SmoothOfRelativeDimension.smooth n _
  have : LocallyOfFiniteType f := locallyOfFiniteType_of_comp f p
  have dim : topologicalKrullDim S ≤ cap := by
    rw [topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field n (f ≫ p)]
    exact_mod_cast hn
  apply hasSmoothProperFiniteModel_of_regularAlterations k p f cap dim
  intro X j π _ _ _ _ _ _ _ bound
  by_cases small : topologicalKrullDim X ≤ 2
  · exact hasRegularAlteration_of_dimension_le_two (π ≫ p) small
  · exact alt π (lt_of_not_ge small) bound

include hi in
/-- Unconditional constructibility in all degrees for the rank-one residue
sheaf on any smooth integral source of dimension at most two. -/
theorem smoothResidueImageDegree_surface (q : ℕ) : SmoothResidueImageDegree k p ℓ 2 q :=
  smoothResidueImageDegree_of_regularAlterations k p ℓ hi 2
    (by intro X _ _ _ π _ high low; exact (not_lt_of_ge low high).elim) q

include hi in
/-- All finite local systems at every positive ℓ-power precision have
constructible ordinary direct images from smooth integral curves and surfaces. -/
theorem smoothSurface_lisse_higherDirectImage {S : Scheme.{0}} [IsIntegral S] [IsNoetherian S]
    (f : S ⟶ (Y)) [IsSeparated f] (n : ℕ) [SmoothOfRelativeDimension n (f ≫ p)] (bound : n ≤ 2)
    (a q : ℕ) (L : EtaleModules.{0,0} (ZMod (ℓ^(a+1))) S)
    (loc : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (ZMod (ℓ^(a+1))) S.smallEtaleTopology L) :
    IsConstructibleEtaleModule (ZMod (ℓ^(a+1))) (((etaleModuleDirectImage.{0,0} (ZMod (ℓ^(a+1))) f).rightDerived q).obj L) := by
  have : Smooth (f ≫ p) := SmoothOfRelativeDimension.smooth n _
  have : IsNormal (Spec (.of k)) := isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed _)
  have : IsNormal S := isNormal_of_smooth (f ≫ p)
  exact lisseImage_primePower_of_residueLisse ℓ a f q
    (fun r _ ↦ smoothResidueImageDegree_lisse k p ℓ 2 r (smoothResidueImageDegree_surface k p ℓ hi r) f n bound)
    L loc

include hi in
/-- For an open of a smooth integral proper model of dimension at most three,
every ordinary direct image of a finite constant ℓ-power module is constructible.
The closed complement may be singular and have components of different dimensions. -/
theorem smoothProperThreefold_open_higherDirectImage {X U : Scheme.{0}} [IsIntegral X] [Nonempty U]
    (π : X ⟶ (Y)) [IsProper π] (n : ℕ) [SmoothOfRelativeDimension n (π ≫ p)] (bound : n ≤ 3)
    (j : U ⟶ X) [IsOpenImmersion j] (a q : ℕ) (M : ModuleCat.{1} (ZMod (ℓ^(a+1))))
    (fg : Module.Finite (ZMod (ℓ^(a+1))) M) :
    IsConstructibleEtaleModule (ZMod (ℓ^(a+1)))
      (((etaleModuleDirectImage.{0,0} (ZMod (ℓ^(a+1))) (j ≫ π)).rightDerived q).obj
        ((constantSheaf U.smallEtaleTopology (ModuleCat.{1} (ZMod (ℓ^(a+1))))).obj M)) := by
  apply smoothProperModel_higherDirectImage_arbitraryBoundary_of_lowerStrata k (π ≫ p) ℓ hi π n q j _ a M fg
  intro Z _ _ u _ d c _ hc dim _ r _ _
  have : SmoothOfRelativeDimension d ((u ≫ π) ≫ p) := by rw [Category.assoc]; infer_instance
  exact smoothResidueImageDegree_surface k p ℓ hi r (u ≫ π) d (by omega)

end DimensionGrowth.Fourier
