/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.Stratification.FourierPerverseHigherBoundary
public import DimensionGrowth.Proofs.Fourier.Perverse.AffineGeometry.FourierPerverseRamifiedModel
public import DimensionGrowth.Proofs.Fourier.Perverse.DerivedCategory.FourierPerverseWindowDirectImage
public import DimensionGrowth.Proofs.Fourier.Perverse.AffineGeometry.FourierPerverseFiniteCoverFiniteness
import StacksFrontier.Homology.DerivedIndexing.Basic
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedDirectImageComposition

/-! Ordinary direct images of the complement of one smooth boundary,
including after composition with a map on the ambient scheme. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
  Stacks.EtaleCohomology Stacks.EtaleCohomology.ExtensionTorsor
namespace DimensionGrowth.Fourier
attribute [local instance] moduleCat_hasLimitsOfSize HasDerivedCategory.standard
  hasSheafify_over_etaleModules_locallyConstantSections
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable (k : Type) [Field k] [IsAlgClosed k] (ℓ : ℕ) [Fact ℓ.Prime] (hi : IsUnit (ℓ : k))
  {X U Z Y : Scheme.{0}} [IsNormal X] [IsIntegral X] [Nonempty U]
  (p : X ⟶ Spec (.of k)) (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
  (i : Z ⟶ X) [IsClosedImmersion i] [CompactSpace Z]
  (comp : Set.range j.base = (Set.range i.base)ᶜ)
local notation "Λ" => ZMod ℓ
local notation "D" f:arg => etaleModuleDirectImage.{0,0} (Λ) f
local notation "E" T:arg => unitSheaf (X := T) ℓ
local notation "A" T:arg => EtaleModules.{0,0} (Λ) T
local notation "R" T:arg => DerivedCategory.Plus.singleFunctor (A T) 0
local notation "H" T:arg n:arg => DerivedCategory.Plus.homologyFunctor (A T) n

include hi comp in
/-- Removing a smooth codimension-c closed stratum needs only the ambient
degree q and the boundary degree q−(2c−1) to keep the composite R^q
constructible. The latter term is absent if q is smaller than 2c−1. -/
theorem smoothBoundary_openStep_higherDirectImage [IsNoetherian Y] (g : X ⟶ Y) (d c q : ℕ) (hc : 0 < c)
    [SmoothOfRelativeDimension (d+c) p] [SmoothOfRelativeDimension d (i ≫ p)]
    (ambient : IsConstructibleEtaleModule (Λ) (((D g).rightDerived q).obj (E X)))
    (boundary : ∀ r : ℕ, r+(2*c-1)=q →
      IsConstructibleEtaleModule (Λ) (((D (i ≫ g)).rightDerived r).obj (E Z))) :
    IsConstructibleEtaleModule (Λ) (((D (j ≫ g)).rightDerived q).obj (E U)) := by
  let h := 2*c-1
  have pos : 0 < h := by dsimp [h]; omega
  have crit : h+1=2*c := by dsimp [h]; omega
  obtain ⟨⟨critical⟩,above⟩ := smoothBoundary_higherDirectImage_purity k ℓ hi p j i comp d c h pos crit
  let Q := IsConstructibleEtaleModule (X := Y) (Λ)
  let M := (D j).rightDerivedFunctorPlus.obj ((R U).obj (E U))
  have cmp (b : ℕ) : (H X (b:ℤ)).obj M ≅ ((D j).rightDerived b).obj (E U) :=
    ((Stacks.DerivedIndexing.rightDerivedIso (D j) b).app (E U)).symm
  have : ((R U).obj (E U)).IsGE 0 := inferInstance
  have ge : M.IsGE 0 := (D j).isGE_rightDerivedFunctorPlus_obj _ 0
  have le : M.IsLE (h:ℤ) := (DerivedCategory.Plus.isLE_iff _ _).mpr fun a ha ↦ by
    obtain ⟨b,rfl⟩ : ∃ b : ℕ, (b:ℤ)=a := ⟨a.toNat,Int.toNat_of_nonneg (by omega)⟩
    exact (above b (by omega)).of_iso (cmp b)
  let eq := (Stacks.DerivedIndexing.rightDerivedIso (D (j ≫ g)) q).app (E U) ≪≫
    (H Y (q:ℤ)).mapIso ((etaleModuleDerivedDirectImageComp.{0,0} (Λ) j g _ rfl).app ((R U).obj (E U)))
  apply Q.prop_of_iso eq.symm
  apply window_directImage_cohomology_constructible (Λ) g 0 (h:ℤ) (q:ℤ) M ge le
  intro a lo upper r sum
  obtain ⟨b,rfl⟩ : ∃ b : ℕ, (b:ℤ)=a := ⟨a.toNat,Int.toNat_of_nonneg lo⟩
  apply Q.prop_of_iso (((D g).rightDerived r).mapIso (cmp b)).symm
  by_cases bottom : b=0
  · subst b
    obtain rfl : q=r := by omega
    exact Q.prop_of_iso (((D g).rightDerived _).mapIso
      ((D j).rightDerivedZeroIsoSelf.app (E U) ≪≫ denseResidueUnitIso ℓ j)).symm ambient
  by_cases top : b=h
  · subst b
    apply Q.prop_of_iso (((D g).rightDerived r).mapIso critical).symm
    exact Q.prop_of_iso (finitePrefix_rightDerivedDirectImageIso (Λ) i g (E Z) r) (boundary r (by omega))
  · have z := smoothBoundary_higherDirectImage_isZero k ℓ hi p j i comp d c b (by omega) (by omega)
    exact Q.prop_of_isZero (((D g).rightDerived r).map_isZero z)

include hi comp in
/-- On a smooth proper model over a noetherian affine base with smooth
boundary, ordinary direct images of finite constant modules are constructible
in every degree and at every positive ℓ-power precision. -/
theorem smoothProperModel_higherDirectImage {B : Type} [CommRing B] [IsNoetherianRing B]
    (g : X ⟶ Spec (.of B)) [IsProper g] (d c : ℕ) (hc : 0 < c)
    [SmoothOfRelativeDimension (d+c) p] [SmoothOfRelativeDimension d (i ≫ p)]
    (a q : ℕ) (L : ModuleCat.{1} (ZMod (ℓ^(a+1)))) (fg : Module.Finite (ZMod (ℓ^(a+1))) L) :
    IsConstructibleEtaleModule (ZMod (ℓ^(a+1)))
      (((etaleModuleDirectImage.{0,0} (ZMod (ℓ^(a+1))) (j ≫ g)).rightDerived q).obj
        ((constantSheaf U.smallEtaleTopology (ModuleCat.{1} (ZMod (ℓ^(a+1))))).obj L)) := by
  apply rightDerived_constant_primePower_of_residue ℓ a (j ≫ g) q _ L fg
  exact smoothBoundary_openStep_higherDirectImage k ℓ hi p j i comp g d c q hc
    (properResidueUnit ℓ g q) (fun r _ ↦ properResidueUnit ℓ (i ≫ g) r)

end DimensionGrowth.Fourier
