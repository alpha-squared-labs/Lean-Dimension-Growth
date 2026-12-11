/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.AffineGeometry.FourierPerverseFiniteNormalization
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.FiniteDirectImage
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheafEffacementCriterion
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedDirectImageComposition
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.ConstantFiniteModule

/-! Ordinary direct images of finite locally constant sheaves from dense
opens of affine space are constructible. Hence the actual perverse
truncation triangles exist for all bounded constructible complexes there. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  hasSheafify_over_etaleModules_locallyConstantSections
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
variable (k : Type) [Field k] (m : ℕ) (Λ : Type) [CommRing Λ] [Finite Λ]
local notation "V" => Spec (.of (MvPolynomial (Fin m) k))
local notation "M₀" => ModuleCat.{1} Λ
local notation "I" f:arg => etaleModuleInverseImage.{0,0} Λ f
local notation "D" f:arg => etaleModuleDirectImage.{0,0} Λ f
local notation "C" X:arg => constantSheaf (Scheme.smallEtaleTopology X) (M₀)

/-- Finite pushforward of a finite constant coefficient sheaf, on the
same small étale site and in the same coefficient universe as the Fourier transform. -/
private theorem finiteConstantDirect_constructible {Y : Scheme.{0}} (π : Y ⟶ (V))
    [IsFinite π] (M : M₀) (fg : Module.Finite Λ M) :
    IsConstructibleEtaleModule Λ ((D π).obj ((C Y).obj M)) := by
  let site := BigEtaleSite.ofSet ({Y,(V)} : Set Scheme.{0})
  have hY : site.Contains Y := BigEtaleSite.contains_ofSet _ (by simp)
  have hX : site.Contains (V) := BigEtaleSite.contains_ofSet _ (by simp)
  let g : site.obj Y hY ⟶ site.obj (V) hX := ObjectProperty.homMk π
  have : IsFinite (site.inclusion.map g) := inferInstanceAs (IsFinite π)
  have : LocallyOfFinitePresentation (site.inclusion.map g) := inferInstanceAs (LocallyOfFinitePresentation π)
  have : CompactSpace (site.obj Y hY).obj := isCompact_univ_iff.mp (by simpa using QuasiCompact.isCompact_preimage (f := π) Set.univ isOpen_univ isCompact_univ)
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian π
  have : QuasiSeparatedSpace (site.obj Y hY).obj := inferInstanceAs (QuasiSeparatedSpace Y)
  have h := isConstructibleEtaleModule_constantSheaf_of_finite site (site.obj Y hY) Λ M fg
  exact (isConstructibleEtaleModule_iff_isConstructibleModuleSheaf Λ site hX _).mpr
    (isConstructibleEtaleModule_directImage_of_isFinite site Λ g h)

/-- For arbitrary boundary monodromy, j_*L embeds in the finite direct
image of a constant sheaf along the normalization of affine space. -/
theorem vectorLisse_denseDirectImage_constructible (W : (V).Opens) (hn : (W : Set (V)).Nonempty)
    (F : EtaleModules.{0,0} Λ W.toScheme)
    (loc : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant Λ W.toScheme.smallEtaleTopology F) :
    IsConstructibleEtaleModule Λ ((D W.ι).obj F) := by
  obtain ⟨S,Y,v,i,π,sur,oi,ne,fi,intY,normY,fac,M,fg,⟨triv⟩⟩ :=
    vectorLisse_normalTrivializingCover k m Λ W hn F loc
  let M' := (C Y).obj M
  let c := (etaleModuleInverseImageAdj.{0,0} Λ i).unit.app M'
  have : IsIso c := lisseOpenUnitIsoInput i Λ (ModuleCat.isFG Λ) M'
    (Stacks.ConstantSheaf.isFiniteTypeLocallyConstant_constantSheaf _ M fg)
  let e : (D i).obj ((C S).obj M) ≅ M' :=
    (D i).mapIso ((etaleModuleInverseImageConstantIso.{0,0} Λ i).app M).symm ≪≫ (asIso c).symm
  let u := (etaleModuleInverseImageAdj.{0,0} Λ v).unit.app F
  have mu : Mono u := mono_etaleModuleInverseImageAdj_unit_app Λ v F
  let a := (D W.ι).map u
  have : Mono a := inferInstanceAs (Mono ((D W.ι).map u))
  let sourceIso := ((D v) ⋙ (D W.ι)).mapIso triv ≪≫
    (etaleModuleDirectImageComp.{0,0} Λ v W.ι (v ≫ W.ι) rfl).app ((C S).obj M) ≪≫
    ((etaleModuleDirectImageComp.{0,0} Λ i π (v ≫ W.ι) fac).app ((C S).obj M)).symm ≪≫ (D π).mapIso e
  let C' : ObjectProperty (EtaleModules.{0,0} Λ (V)) := IsConstructibleEtaleModule (X := (V)) Λ
  have : C'.IsSerreClass := constructibleSerre Λ (V)
  exact C'.prop_of_mono a (C'.prop_of_iso sourceIso.symm (finiteConstantDirect_constructible k m Λ π M fg))

/-- Every bounded constructible finite-coefficient étale complex on the
affine plane over any field has its middle-perverse truncation triangle. -/
theorem hasVectorPerverseTruncations_plane : HasVectorPerverseTruncations k 2 Λ :=
  hasPlanePerverseTruncations_of_denseDirectImage k Λ
    (vectorLisse_denseDirectImage_constructible k 2 Λ)

end DimensionGrowth.Fourier
