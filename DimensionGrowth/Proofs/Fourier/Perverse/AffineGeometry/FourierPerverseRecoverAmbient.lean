/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.Stratification.FourierPerverseHigherStratifiedBoundary
public import DimensionGrowth.Proofs.Fourier.Perverse.GenericFibres.FourierPerverseSmoothBoundaryTriangle

/-! Recovering ordinary direct images on a smooth model from a specified
nonempty open and the smooth strata of its actual closed complement. -/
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

variable (k : Type) [Field k] (ℓ : ℕ) [Fact ℓ.Prime] (hi : IsUnit (ℓ : k))
  {X Y : Scheme.{0}}
  (p : X ⟶ Spec (.of k)) (g : X ⟶ Y)
local notation "Λ" => ZMod ℓ
local notation "D" f:arg => etaleModuleDirectImage.{0,0} (Λ) f
local notation "E" T:arg => unitSheaf (X := T) ℓ

/-- To recover degree q on the ambient model, the boundary term on a
codimension-c smooth stratum occurs in the single degree r with r+2c=q. -/
@[expose] def SmoothAmbientBoundaryStratumFiniteness (n q : ℕ) (O : X.Opens) : Prop :=
  ∀ {T : Scheme.{0}} [IsNoetherian T] [IsIntegral T] (u : T ⟶ X) [IsImmersion u]
    (d c : ℕ) [SmoothOfRelativeDimension d (u ≫ p)], 0 < c → d+c=n →
    Set.range u.base ⊆ (O : Set X)ᶜ → ∀ r : ℕ, r+2*c=q →
      IsConstructibleEtaleModule (Λ) (((D (u ≫ g)).rightDerived r).obj (E T))

/-- In the perverse degree window, the lower-dimensional reverse test uses
degrees inside the smaller stratum's own window, including degree zero. -/
theorem smoothAmbientBoundaryStratumFiniteness_of_window (n q : ℕ) (hq : q+2 ≤ n) (O : X.Opens)
    (test : ∀ {T : Scheme.{0}} [IsNoetherian T] [IsIntegral T] (u : T ⟶ X) [IsImmersion u]
      (d : ℕ) [SmoothOfRelativeDimension d (u ≫ p)], d < n → Set.range u.base ⊆ (O : Set X)ᶜ →
      ∀ r : ℕ, r+2 ≤ q → r+2 ≤ d →
        IsConstructibleEtaleModule (Λ) (((D (u ≫ g)).rightDerived r).obj (E T))) :
    SmoothAmbientBoundaryStratumFiniteness k ℓ p g n q O := by
  intro T _ _ u _ d c _ hc dim inside r degree
  exact test u d (by omega) inside r (by omega) (by omega)

variable [IsAlgClosed k] [IsNoetherian X] [IsIntegral X] [IsNoetherian Y]

include hi in
/-- On a smooth integral model, finiteness on the given dense open, together
with the indicated lower degrees on its closed boundary, implies finiteness
on the whole model. The target is any Noetherian scheme and the morphism
to it is arbitrary. -/
theorem smoothModel_ambient_higherResidue_of_open_and_lowerStrata (n q : ℕ)
    [SmoothOfRelativeDimension n p] (O : X.Opens) (ne : (O : Set X).Nonempty)
    (onOpen : IsConstructibleEtaleModule (Λ) (((D (O.ι ≫ g)).rightDerived q).obj (E O.toScheme)))
    (test : SmoothAmbientBoundaryStratumFiniteness k ℓ p g n q O) :
    IsConstructibleEtaleModule (Λ) (((D g).rightDerived q).obj (E X)) := by
  have : Smooth p := SmoothOfRelativeDimension.smooth n _
  have : IsLocallyNoetherian X := IsNoetherian.toIsLocallyNoetherian
  have : IsNormal (Spec (.of k)) := isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed _)
  have : IsNormal X := isNormal_of_smooth p
  let C (W : X.Opens) := IsConstructibleEtaleModule (Λ)
    (((D (W.ι ≫ g)).rightDerived q).obj (E W.toScheme))
  let CX := IsConstructibleEtaleModule (Λ) (((D g).rightDerived q).obj (E X))
  let P (W : X.Opens) := O ≤ W → C W → CX
  suffices h : P O from h le_rfl onOpen
  apply smoothOpen_induction_on_arbitraryBoundary k p n P _ _ O ne
  · intro _ full
    let t := (⊤ : X.Opens).ι
    have : IsIso t := X.topIso.isIso_hom
    have : Nonempty (⊤ : X.Opens).toScheme := (ne.mono (show O ≤ ⊤ from le_top)).to_subtype
    let e := finitePrefix_rightDerivedDirectImageIso (Λ) t g (E _) q ≪≫
      ((D g).rightDerived q).mapIso (denseResidueUnitIso ℓ t)
    exact (IsConstructibleEtaleModule (Λ)).prop_of_iso e full
  · intro W V h nw T _ _ z _ d c hc dim sm comp ih ow onW
    let j := X.homOfLE h.le
    have fj : j ≫ V.ι = W.ι := Scheme.homOfLE_ι X _
    have : Nonempty W.toScheme := nw.to_subtype
    have : Nonempty V.toScheme := (nw.mono h.le).to_subtype
    have : IsIntegral V.toScheme := isIntegral_of_isOpenImmersion V.ι
    have : IsNormal V.toScheme := isNormal_of_smooth V.ι
    have : SmoothOfRelativeDimension (d+c) (V.ι ≫ p) := by rw [dim,← zero_add n]; infer_instance
    have : SmoothOfRelativeDimension d ((z ≫ V.ι) ≫ p) := by rwa [Category.assoc]
    apply ih (ow.trans h.le)
    apply smoothBoundary_ambient_higherDirectImage k ℓ hi (V.ι ≫ p) j z comp (V.ι ≫ g) d c q hc
    · rw [←Category.assoc,fj]
      exact onW
    · intro r hr
      rw [←Category.assoc]
      exact test (z ≫ V.ι) d c hc dim (addedBoundary_subset_originalComplement ow h.le z comp) r hr

include hi in
/-- For a specified dense open immersion U → X, its rank-one residue direct
image and lower boundary terms recover the rank-one residue direct image on X. -/
theorem smoothModel_ambient_higherResidue_of_denseOpen_and_lowerStrata (n q : ℕ)
    [SmoothOfRelativeDimension n p] {U : Scheme.{0}} [Nonempty U] (j : U ⟶ X) [IsOpenImmersion j]
    (onOpen : IsConstructibleEtaleModule (Λ) (((D (j ≫ g)).rightDerived q).obj (E U)))
    (test : SmoothAmbientBoundaryStratumFiniteness k ℓ p g n q j.opensRange) :
    IsConstructibleEtaleModule (Λ) (((D g).rightDerived q).obj (E X)) := by
  let O := j.opensRange
  let u := j.isoOpensRange.hom
  have : IsIso u := j.isoOpensRange.isIso_hom
  have ne : (O : Set X).Nonempty := Set.range_nonempty _
  have : Nonempty O.toScheme := ne.to_subtype
  have : IsIntegral O.toScheme := isIntegral_of_isOpenImmersion O.ι
  have : Smooth p := SmoothOfRelativeDimension.smooth n p
  have : IsNormal (Spec (.of k)) := isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed _)
  have : IsNormal X := isNormal_of_smooth p
  have : IsNormal O.toScheme := isNormal_of_smooth O.ι
  let e := finitePrefix_rightDerivedDirectImageIso (Λ) u (O.ι ≫ g) (E U) q ≪≫
    ((D (O.ι ≫ g)).rightDerived q).mapIso (denseResidueUnitIso ℓ u)
  have fac : u ≫ O.ι ≫ g = j ≫ g := by rw [← Category.assoc,j.isoOpensRange_hom_ι]
  apply smoothModel_ambient_higherResidue_of_open_and_lowerStrata k ℓ hi p g n q O ne _ test
  rw [←fac] at onOpen
  exact (IsConstructibleEtaleModule (Λ)).prop_of_iso e onOpen

include hi in
/-- For a specified dense open immersion U → X, the same residue test recovers
the whole model's direct image for every finite constant ℓ-power module. -/
theorem smoothModel_ambient_higherDirectImage_of_denseOpen_and_lowerStrata (n q : ℕ)
    [SmoothOfRelativeDimension n p] {U : Scheme.{0}} [Nonempty U] (j : U ⟶ X) [IsOpenImmersion j]
    (onOpen : IsConstructibleEtaleModule (Λ) (((D (j ≫ g)).rightDerived q).obj (E U)))
    (test : SmoothAmbientBoundaryStratumFiniteness k ℓ p g n q j.opensRange)
    (a : ℕ) (M : ModuleCat.{1} (ZMod (ℓ^(a+1)))) (fg : Module.Finite (ZMod (ℓ^(a+1))) M) :
    IsConstructibleEtaleModule (ZMod (ℓ^(a+1)))
      (((etaleModuleDirectImage.{0,0} (ZMod (ℓ^(a+1))) g).rightDerived q).obj
        ((constantSheaf X.smallEtaleTopology (ModuleCat.{1} (ZMod (ℓ^(a+1))))).obj M)) := by
  exact rightDerived_constant_primePower_of_residue ℓ a g q
    (smoothModel_ambient_higherResidue_of_denseOpen_and_lowerStrata k ℓ hi p g n q j onOpen test) M fg

end DimensionGrowth.Fourier
