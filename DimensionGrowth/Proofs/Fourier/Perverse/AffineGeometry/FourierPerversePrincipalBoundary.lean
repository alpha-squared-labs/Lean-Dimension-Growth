/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.SupportBounds.FourierPerverseThreeSpaceCyclic
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.PrincipalDivisor
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.FiniteDirectImage
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.ConstantFiniteModule
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.HigherDirectImageTorsionDevissage
import StacksFrontier.CategoryTheory.Abelian.ExtKillingByMonomorphisms

/-! Constructibility for R¹ of the complement of a principal smooth
divisor, and the resulting three-space truncation at all cyclic levels. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
  Stacks.EtaleCohomology Stacks.EtaleCohomology.ExtensionTorsor
namespace DimensionGrowth.Fourier
attribute [local instance] moduleCat_hasLimitsOfSize HasDerivedCategory.standard
  hasSheafify_over_etaleModules_locallyConstantSections Abelian.hasFiniteBiproducts
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

private theorem map_power_constructible (R : Type) [CommRing R] [Finite R] (X : Scheme.{0}) [IsNoetherian X]
    (J : ModuleCat.{1} R ⥤ EtaleModules.{0,0} R X) [J.Additive]
    (h : IsConstructibleEtaleModule R (J.obj (ModuleCat.of R (ULift.{1} R))))
    (ι : Type 1) [Fintype ι] : IsConstructibleEtaleModule R (J.obj (ModuleCat.of R (ι → R))) := by
  let C := IsConstructibleEtaleModule (X := X) R
  have : C.IsSerreClass := constructibleSerre R X
  let L := ModuleCat.of R (ULift.{1} R)
  let F (_ : Fin (Fintype.card ι)) := J.obj L
  obtain ⟨α,β,eq⟩ := finitePower_identity_sum R ι
  let f := biproduct.lift (f := F) (fun i ↦ J.map (α i))
  let g := biproduct.desc (f := F) (fun i ↦ J.map (β i))
  have fg : f ≫ g = 𝟙 _ := by
    dsimp only [f,g]
    rw [biproduct.lift_desc,←J.map_id,←eq,J.map_sum]
    simp [Functor.map_comp]
  have : Mono f := @IsSplitMono.mono _ _ _ _ f (IsSplitMono.mk' ⟨g,fg⟩)
  exact C.prop_of_mono f (Stacks.ExtKilling.prop_biproduct (P := C) F (fun _ ↦ h))

variable (k : Type) [Field k] [IsAlgClosed k] (N : ℕ) [NeZero N] (hi : IsUnit (N : k))
local notation "Λ" => ZMod N
local notation "V" m:arg => Spec (.of (MvPolynomial (Fin m) k))
local notation "D" f:arg => etaleModuleDirectImage.{0,0} (Λ) f
local notation "C₀" X:arg => constantSheaf (Scheme.smallEtaleTopology X) (ModuleCat.{1} (Λ))

include hi in
/-- On the complement of a smooth principal divisor in affine space,
R¹j_* of every finite constant coefficient module is constructible,
including modules with nontrivial annihilator. -/
theorem vectorPrincipalBoundary_firstDirectImage_constant (m : ℕ) (φ : (V m) ⟶ Purity.affineLine k)
    [Smooth φ] {T : Scheme.{0}} (i : T ⟶ (V m)) [IsClosedImmersion i]
    (ψ : T ⟶ Spec (.of k)) (square : IsPullback i ψ φ (Purity.origin k))
    (ne : ((Purity.complementOpen φ) : Set (V m)).Nonempty)
    (M : ModuleCat.{1} (Λ)) (fg : Module.Finite (Λ) M) :
    IsConstructibleEtaleModule (Λ) ((((D (Purity.complementOpen φ).ι).rightDerived 1)).obj
      ((C₀ (Purity.complementOpen φ).toScheme).obj M)) := by
  let W := Purity.complementOpen φ
  let J := D W.ι
  let E := Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives J
  let Q := IsConstructibleEtaleModule (X := (V m)) (Λ)
  have : Q.IsSerreClass := constructibleSerre (Λ) (V m)
  have unit : Q ((J.rightDerived 1).obj (unitSheaf (X := W.toScheme) N)) := by
    obtain ⟨e⟩ := Purity.nonempty_moduleRightDerived_one_complement_iso hi φ i ψ square
    apply Q.prop_of_iso e.symm
    let site := BigEtaleSite.ofSet ({T,(V m)} : Set Scheme.{0})
    have ht : site.Contains T := BigEtaleSite.contains_ofSet _ (by simp)
    have hv : site.Contains (V m) := BigEtaleSite.contains_ofSet _ (by simp)
    let f : site.obj T ht ⟶ site.obj (V m) hv := ObjectProperty.homMk i
    have : IsFinite (site.inclusion.map f) := inferInstanceAs (IsFinite i)
    have : LocallyOfFinitePresentation (site.inclusion.map f) := inferInstanceAs (LocallyOfFinitePresentation i)
    have : CompactSpace (site.obj T ht).obj := QuasiCompact.compactSpace_of_compactSpace i
    have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian i
    have : QuasiSeparatedSpace (site.obj T ht).obj := inferInstanceAs (QuasiSeparatedSpace T)
    let L := ModuleCat.of (Λ) (ULift.{1} (Λ))
    have h := isConstructibleEtaleModule_constantSheaf_of_finite site (site.obj T ht) (Λ) L inferInstance
    exact (isConstructibleEtaleModule_iff_isConstructibleModuleSheaf (Λ) site hv _).mpr
      (isConstructibleEtaleModule_directImage_of_isFinite site (Λ) f h)
  obtain ⟨ι,fi,T',ft,u,v,w,ex⟩ := exists_finitePower_shortExact N M fg
  let S := (ShortComplex.mk u v w).map (C₀ W.toScheme)
  have seq : S.ShortExact := ex.map_of_exact _
  have : (J.rightDerived 1).Additive := E.additive 1
  apply Q.prop_X₂_of_exact (E.exact_δ₂ seq 0)
  · apply Q.prop_of_iso (J.rightDerivedZeroIsoSelf.app S.X₃).symm
    exact vectorLisse_denseDirectImage_constructible k m (Λ) W ne _ 
      (Stacks.ConstantSheaf.isFiniteTypeLocallyConstant_constantSheaf _ T' ft)
  · exact map_power_constructible (Λ) (V m) ((C₀ W.toScheme) ⋙ J.rightDerived 1) unit ι

include hi in
/-- The full perverse truncation triangle for a three-degree complex lisse
off a smooth principal divisor, with arbitrary finite constant H⁻² there.
Both higher cohomology sheaves may have monodromy. -/
theorem threeSpacePerverseTruncation_principalBoundary (φ : (V 3) ⟶ Purity.affineLine k)
    [Smooth φ] {T : Scheme.{0}} (i : T ⟶ (V 3)) [IsClosedImmersion i]
    (ψ : T ⟶ Spec (.of k)) (square : IsPullback i ψ φ (Purity.origin k))
    (ne : ((Purity.complementOpen φ) : Set (V 3)).Nonempty)
    (K : (vectorBoundedConstructible k 3 (Λ)).FullSubcategory) (ge : K.obj.IsGE (-2)) (le : K.obj.IsLE 0)
    (ls : ∀ q : ℤ, -2 ≤ q → q ≤ 0 → Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (Λ)
      (Purity.complementOpen φ).toScheme.smallEtaleTopology
      ((etaleModuleInverseImage.{0,0} (Λ) (Purity.complementOpen φ).ι).obj
        ((DerivedCategory.Plus.homologyFunctor _ q).obj K.obj)))
    (M : ModuleCat.{1} (Λ)) (fg : Module.Finite (Λ) M)
    (triv : ((etaleModuleInverseImage.{0,0} (Λ) (Purity.complementOpen φ).ι).obj
        ((DerivedCategory.Plus.homologyFunctor _ (-2)).obj K.obj)) ≅
        (C₀ (Purity.complementOpen φ).toScheme).obj M) :
    (vectorUpperCondition k 3 (Λ) 0).extensionProduct (vectorUpperCondition k 3 (Λ) 0).rightOrthogonal K := by
  apply threeSpacePerverseTruncation_of_denseFirstDirectImage k N hi K ge le (Purity.complementOpen φ) ne ls
  exact (IsConstructibleEtaleModule (Λ)).prop_of_iso
    (((D (Purity.complementOpen φ).ι).rightDerived 1).mapIso triv).symm
    (vectorPrincipalBoundary_firstDirectImage_constant k N hi 3 φ i ψ square ne M fg)

end DimensionGrowth.Fourier
