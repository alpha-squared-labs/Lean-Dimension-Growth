/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.CurvesAndSurfaces.FourierPerversePlaneOpenGluing
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.GaloisTrivializationExists
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.GaloisTrivializationInverseImage
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleModuleExtRestriction
public import StacksFrontier.AlgebraicGeometry.Morphisms.Affine.QuasiAffineQuasiFinite
public import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.RelativeNormal
public import StacksFrontier.AlgebraicGeometry.Variety.OneDimensional.NormalizationOverField
import StacksFrontier.AlgebraicGeometry.Curves.FiniteEtaleCoverConstantField

/-! A finite normal cover above an affine space extends a connected finite
étale cover trivializing a locally constant sheaf on a nonempty open. -/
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
again covers the base and its composite with the open immersion factors
through a finite normalization of the affine space. -/
theorem vectorLisse_normalTrivializingCover (W : (V).Opens) (hn : (W : Set (V)).Nonempty)
    (F : EtaleModules.{0,0} Λ W.toScheme)
    (loc : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant Λ W.toScheme.smallEtaleTopology F) :
    ∃ (S Y : Scheme.{0}) (v : S ⟶ W.toScheme) (i : S ⟶ Y) (π : Y ⟶ (V)),
      Surjective v ∧ IsOpenImmersion i ∧ Nonempty S ∧ IsFinite π ∧ IsIntegral Y ∧
      IsNormal Y ∧ v ≫ W.ι = i ≫ π ∧ ∃ M : M₀, Module.Finite Λ M ∧
      Nonempty ((I v).obj F ≅ (C S).obj M) := by
  have : Nonempty W.toScheme := hn.to_subtype
  have : IsIntegral W.toScheme := isIntegral_of_isOpenImmersion W.ι
  have : IsNormal (V) := isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed _)
  have : IsNormal W.toScheme := isNormal_of_smooth W.ι
  obtain ⟨E,fe,ne,M,fg,⟨iso⟩⟩ := exists_finiteEtale_trivialization
    (isGeometricallyUnibranch_of_isNormal (X := W.toScheme)) loc
  let e₀ : E.left ⟶ W.toScheme := E.hom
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
  let v : U.toScheme ⟶ W.toScheme := U.ι ≫ e₀
  have ev : Etale v := inferInstanceAs (Etale (U.ι ≫ e₀))
  have fv : IsFinite v := inferInstanceAs (IsFinite (U.ι ≫ e₀))
  have sur : Surjective v := ⟨by
    rw [← Set.range_eq_univ]
    exact IsClopen.eq_univ ⟨v.isClosedMap.isClosed_range,v.isOpenMap.isOpen_range⟩ (Set.range_nonempty _)⟩
  let f := v ≫ W.ι
  let p := fourierVectorBase k m
  have : LocallyOfFiniteType p := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : IsNormal f.normalization := isNormal_normalization f (finite_irreducibleComponents_of_isCompact _)
  have fin := isFinite_fromNormalization_of_locallyOfFiniteType_over_field k p (f ≫ p) f rfl
  have et := etaleModuleInverseImageIsoConstantOfOverPullback E Λ F M iso
  refine ⟨U.toScheme,f.normalization,v,f.toNormalization,f.fromNormalization,sur,?_,inferInstance,
    fin,inferInstance,inferInstance,?_,M,fg,⟨?_⟩⟩
  · exact (isOpenImmersion_toNormalization_and_isIntegralHom_fromNormalization f).1
  · exact (Scheme.Hom.toNormalization_fromNormalization f).symm
  · exact (etaleModuleInverseImageCompIso.{0,0} Λ U.ι E.hom).app F ≪≫
      (I U.ι).mapIso et ≪≫ (etaleModuleInverseImageConstantIso.{0,0} Λ U.ι).app M

end DimensionGrowth.Fourier
