/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricAffineVanishing
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.PurityComplexAffineVanishing
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.Bounded

/-! An absolute cohomological bound for the ordinary direct images in
Deligne's induction. It applies over a separably closed ground field even
when the integral parameter scheme has positive dimension. -/
public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory CategoryTheory.Limits
  Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
open EtaleCompactSections (coefficientAnnihilator_map)
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable (k : Type) [Field k] [IsSepClosed k] [NeZero (2 : k)]

/-- A quasi-compact map from a scheme of dimension at most d locally of
finite type over k has binary-power ordinary direct images zero above 2d.
Neither the sheaf nor its direct images need a constructibility hypothesis. -/
theorem ordinaryDirectImage_zero_above_twice_dimension {X Y : Scheme.{0}} (f : X ⟶ Y)
    [QuasiCompact f] (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (d : ℕ) (dim : topologicalKrullDim X ≤ d) (a : ℕ)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{1}) (ann : 2^a • 𝟙 F = 0)
    (q : ℕ) (high : d+d < q) : IsZero (((smallEtalePushforwardAb f).rightDerived q).obj F) := by
  refine SmoothBaseChange.isZero_rightDerived_pushforward_of_affineEtale f q F fun Z ↦ ?_
  let V := (AffineEtale.Spec Y).obj Z
  let W := (smallEtaleBaseChange f).obj V
  have : IsAffine V.left := inferInstanceAs (IsAffine (Spec Z.left.unop))
  have : CompactSpace W.left := by
    change CompactSpace (pullback V.hom f : Scheme.{0})
    have : QuasiCompact (pullback.fst V.hom f) := MorphismProperty.pullback_fst V.hom f inferInstance
    have : CompactSpace ((𝟭 Scheme).obj V.left) := inferInstanceAs (CompactSpace V.left)
    exact QuasiCompact.compactSpace_of_compactSpace (pullback.fst V.hom f)
  let u := W.left ↘ X
  have : LocallyOfFiniteType (u ≫ p) := MorphismProperty.comp_mem _ _ _ (by infer_instance) inferInstance
  have : IsLocallyNoetherian W.left := LocallyOfFiniteType.isLocallyNoetherian (u ≫ p)
  have : IsNoetherian W.left := ⟨⟩
  have : HasExt.{1} (Sheaf W.left.smallEtaleTopology AddCommGrpCat.{1}) :=
    have := isGrothendieckAbelian_sheaf_smallEtale_objectUniverse W.left
    inferInstance
  apply SmoothBaseChange.isZero_rightDerived_sectionsOverObject_of_subsingleton W q F
  exact fourierGeometricQcqsVanishing d (u ≫ p)
    ((SmoothBaseChange.topologicalKrullDim_le_of_etale u).trans dim) a _
    (coefficientAnnihilator_map (etaleRestriction.{0,0} u) ann) q high

local instance amplitudeModuleSheafify {Λ : Type} [CommRing Λ] (X : Scheme.{0}) :
    HasSheafify X.smallEtaleTopology (ModuleCat.{1} Λ) := etaleModules_hasSheafify.{0,0} Λ X
local instance amplitudeModuleAbelian {Λ : Type} [CommRing Λ] (X : Scheme.{0}) :
    Abelian (EtaleModules.{0,0} Λ X) := etaleModules_abelian.{0,0} Λ X
local instance amplitudeModuleEnoughInjectives {Λ : Type} [CommRing Λ] (X : Scheme.{0}) :
    EnoughInjectives (EtaleModules.{0,0} Λ X) := etaleModules_enoughInjectives.{0,0} Λ X

/-- A coefficient ring killed by a power of two gives the same absolute
bound on the original module-valued higher direct images. -/
theorem ordinaryModuleImage_zero_above_twice_dimension (Λ : Type) [CommRing Λ]
    {X Y : Scheme.{0}} (f : X ⟶ Y) [QuasiCompact f] (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (d : ℕ) (dim : topologicalKrullDim X ≤ d) (a : ℕ) (ann : ((2^a : ℕ) : Λ) = 0)
    (F : EtaleModules.{0,0} Λ X) (q : ℕ) (high : d+d < q) :
    IsZero (((etaleModuleDirectImage.{0,0} Λ f).rightDerived q).obj F) := by
  have killed : (2^a : ℕ) • 𝟙 F = 0 := by
    ext U x
    change (2^a : ℕ) • (x : F.obj.obj U) = 0
    rw [← Nat.cast_smul_eq_nsmul Λ,ann,zero_smul]
  apply isZero_of_isZero_etaleModuleForget_obj.{0} Λ Y
  exact (ordinaryDirectImage_zero_above_twice_dimension k f p d dim a _
    (coefficientAnnihilator_map (etaleModuleForgetAb.{0,0} Λ X) killed) q high).of_iso
    (etaleModuleForgetRightDerivedDirectImageIso.{0} Λ f F q)

/-- Finite-type schemes over a field have a finite global dimension bound,
including empty and nonseparated schemes. -/
theorem exists_sourceDimension_bound {K : Type} [Field K] {X : Scheme.{0}}
    (p : X ⟶ Spec (.of K)) [LocallyOfFiniteType p] [QuasiCompact p] :
    ∃ d : ℕ, topologicalKrullDim X ≤ d := by
  let y : Spec (.of K) := default
  obtain ⟨d,hd⟩ := exists_topologicalKrullDim_fiber_le p
  have h : IsHomeomorph (p.fiberι y) := isHomeomorph_iff_isEmbedding_surjective.mpr
    ⟨(p.fiberι y).isEmbedding,fun x ↦ ⟨(p.fiberHomeo y).symm ⟨x,Subsingleton.elim _ _⟩,p.fiberι_fiberHomeo_symm _ _⟩⟩
  exact ⟨d,((IsHomeomorph.topologicalKrullDim_eq _ h).symm.le).trans (hd y)⟩

end DimensionGrowth.Fourier
