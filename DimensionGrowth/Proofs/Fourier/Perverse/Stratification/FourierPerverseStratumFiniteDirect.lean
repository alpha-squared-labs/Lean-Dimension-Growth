/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.CurvesAndSurfaces.FourierPerversePlane
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.ConstantFiniteModule
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedDirectImageComposition
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheafEffacementCriterion
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ConstructibleSheaves.FiniteDirectImage
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.GaloisTrivializationExists
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.GaloisTrivializationInverseImage
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleModuleExtRestriction
public import StacksFrontier.AlgebraicGeometry.Morphisms.Affine.QuasiAffineQuasiFinite
public import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.RelativeNormal
public import StacksFrontier.AlgebraicGeometry.Variety.OneDimensional.NormalizationOverField
import StacksFrontier.AlgebraicGeometry.Curves.FiniteEtaleCoverConstantField

/-! A finite normal cover above an affine space extends a connected finite
étale cover trivializing a local system on a normal quasi-finite stratum. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] moduleCat_hasLimitsOfSize hasSheafify_over_etaleModules_locallyConstantSections
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
variable (k : Type) [Field k] (m : ℕ) (Λ : Type) [CommRing Λ]
local notation "V" => Spec (.of (MvPolynomial (Fin m) k))
local notation "M₀" => ModuleCat.{1} Λ
local notation "I" f:arg => etaleModuleInverseImage.{0,0} Λ f
local notation "C" X:arg => constantSheaf (Scheme.smallEtaleTopology X) (M₀)

/-- A connected component of a nonempty finite étale trivializing cover
again covers its stratum. Its composite with the quasi-finite map factors
through an open in a scheme finite over the affine space. -/
theorem vectorStratum_normalTrivializingCover {W : Scheme.{0}} [IsIntegral W] [IsNormal W]
    [IsNoetherian W] (j : W ⟶ (V)) [IsSeparated j] [LocallyQuasiFinite j] [LocallyOfFiniteType j] [QuasiCompact j]
    (F : EtaleModules.{0,0} Λ W)
    (loc : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant Λ W.smallEtaleTopology F) :
    ∃ (S Y : Scheme.{0}) (v : S ⟶ W) (i : S ⟶ Y) (π : Y ⟶ (V)),
      Surjective v ∧ IsOpenImmersion i ∧ Nonempty S ∧ IsFinite π ∧ IsIntegral Y ∧
      IsNormal Y ∧ v ≫ j = i ≫ π ∧ ∃ M : M₀, Module.Finite Λ M ∧
      Nonempty ((I v).obj F ≅ (C S).obj M) := by
  obtain ⟨E,fe,ne,M,fg,⟨iso⟩⟩ := exists_finiteEtale_trivialization
    (isGeometricallyUnibranch_of_isNormal (X := W)) loc
  let e₀ : E.left ⟶ W := E.hom
  have : Etale e₀ := E.prop
  have : IsFinite e₀ := fe
  have : IsNormal E.left := isNormal_of_smooth e₀
  have : CompactSpace E.left := isCompact_univ_iff.mp (by simpa using QuasiCompact.isCompact_preimage (f := e₀) Set.univ isOpen_univ isCompact_univ)
  have : IsLocallyNoetherian E.left := LocallyOfFiniteType.isLocallyNoetherian e₀
  have : IsNoetherian E.left := ⟨⟩
  let x : E.left := Classical.choice ne
  let c : _root_.ConnectedComponents E.left := x
  let U := E.left.connectedComponentOpens c
  have : IsClosedImmersion U.ι := ⟨⟨U.ι.isOpenEmbedding.isEmbedding,by
    rw [U.range_ι]; exact E.left.isClosed_connectedComponentOpens c⟩⟩
  have us : (U : Set E.left) = connectedComponent x := by
    rw [show U = E.left.connectedComponentOpens c by rfl,E.left.coe_connectedComponentOpens]
    exact connectedComponents_preimage_singleton
  have : ConnectedSpace U.toScheme := isConnected_iff_connectedSpace.mp (us ▸ isConnected_connectedComponent)
  have : IsNormal U.toScheme := isNormal_of_smooth U.ι
  have : IrreducibleSpace U.toScheme := irreducibleSpace_of_isNormal_of_connectedSpace _ inferInstance
  have : IsReduced U.toScheme := isReduced_of_isNormal _
  have : IsIntegral U.toScheme := isIntegral_of_irreducibleSpace_of_isReduced _
  let v : U.toScheme ⟶ W := U.ι ≫ e₀
  have ev : Etale v := inferInstanceAs (Etale (U.ι ≫ e₀))
  have fv : IsFinite v := inferInstanceAs (IsFinite (U.ι ≫ e₀))
  have sur : Surjective v := ⟨by
    rw [← Set.range_eq_univ]
    exact IsClopen.eq_univ ⟨v.isClosedMap.isClosed_range,v.isOpenMap.isOpen_range⟩ (Set.range_nonempty _)⟩
  let f := v ≫ j
  let p := fourierVectorBase k m
  have : LocallyOfFiniteType p := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : IsNormal f.normalization := isNormal_normalization f (finite_irreducibleComponents_of_isCompact _)
  have fin : IsFinite f.fromNormalization := isFinite_fromNormalization_of_locallyOfFiniteType_over_field k p (f ≫ p) f rfl
  have et := etaleModuleInverseImageIsoConstantOfOverPullback E Λ F M iso
  refine ⟨U.toScheme,f.normalization,v,f.toNormalization,f.fromNormalization,sur,?_,inferInstance,
    fin,inferInstance,inferInstance,?_,M,fg,⟨?_⟩⟩
  · exact (isOpenImmersion_toNormalization_and_isIntegralHom_fromNormalization f).1
  · exact (Scheme.Hom.toNormalization_fromNormalization f).symm
  · exact (etaleModuleInverseImageCompIso.{0,0} Λ U.ι E.hom).app F ≪≫
      (I U.ι).mapIso et ≪≫ (etaleModuleInverseImageConstantIso.{0,0} Λ U.ι).app M

variable [Finite Λ]
local notation "D" f:arg => etaleModuleDirectImage.{0,0} Λ f
/-- Finite pushforward of a finite constant coefficient sheaf, on the
same small étale site and in the same coefficient universe as the Fourier transform. -/
private theorem stratumFiniteConstant_constructible {Y : Scheme.{0}} (π : Y ⟶ (V))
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
theorem vectorStratum_lisseDirectImage_constructible {W : Scheme.{0}} [IsIntegral W] [IsNormal W]
    [IsNoetherian W] (j : W ⟶ (V)) [IsSeparated j] [LocallyQuasiFinite j] [LocallyOfFiniteType j] [QuasiCompact j]
    (F : EtaleModules.{0,0} Λ W)
    (loc : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant Λ W.smallEtaleTopology F) :
    IsConstructibleEtaleModule Λ ((D j).obj F) := by
  obtain ⟨S,Y,v,i,π,sur,oi,ne,fi,intY,normY,fac,M,fg,⟨triv⟩⟩ :=
    vectorStratum_normalTrivializingCover k m Λ j F loc
  let M' := (C Y).obj M
  let c := (etaleModuleInverseImageAdj.{0,0} Λ i).unit.app M'
  have : IsIso c := lisseOpenUnitIsoInput i Λ (ModuleCat.isFG Λ) M'
    (Stacks.ConstantSheaf.isFiniteTypeLocallyConstant_constantSheaf _ M fg)
  let e : (D i).obj ((C S).obj M) ≅ M' :=
    (D i).mapIso ((etaleModuleInverseImageConstantIso.{0,0} Λ i).app M).symm ≪≫ (asIso c).symm
  let u := (etaleModuleInverseImageAdj.{0,0} Λ v).unit.app F
  have mu : Mono u := mono_etaleModuleInverseImageAdj_unit_app Λ v F
  let a := (D j).map u
  have : Mono a := inferInstanceAs (Mono ((D j).map u))
  let sourceIso := ((D v) ⋙ (D j)).mapIso triv ≪≫
    (etaleModuleDirectImageComp.{0,0} Λ v j (v ≫ j) rfl).app ((C S).obj M) ≪≫
    ((etaleModuleDirectImageComp.{0,0} Λ i π (v ≫ j) fac).app ((C S).obj M)).symm ≪≫ (D π).mapIso e
  let C' : ObjectProperty (EtaleModules.{0,0} Λ (V)) := IsConstructibleEtaleModule (X := (V)) Λ
  have : C'.IsSerreClass := constructibleSerre Λ (V)
  exact C'.prop_of_mono a (C'.prop_of_iso sourceIso.symm (stratumFiniteConstant_constructible k m Λ π M fg))

end DimensionGrowth.Fourier
