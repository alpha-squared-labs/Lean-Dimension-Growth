/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.SupportBounds.FourierPerverseSupportCodimension
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierSupportCoordinates
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.AffineSpaceSmooth

/-! The stalkwise perverse support condition bounds Ext in every degree
on each smooth locally closed stratum of affine space. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Topology
  Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (k : Type) [Field k] (m : ℕ)
local notation "V" => Spec (.of (MvPolynomial (Fin m) k))
local notation "π" => fourierVectorBase k m

/-- The geometric upper condition in degrees −s and higher bounds the
dimension of the closure of the actual stalk support in degree −s. -/
theorem vectorUpper_supportClosure_dimension (Λ : Type) [CommRing Λ] [Finite Λ]
    (K : (vectorBoundedConstructible k m Λ).FullSubcategory) (up : vectorUpperCondition k m Λ 0 K)
    (i : ℤ) (hi : i ≤ 0) :
    topologicalKrullDim (closure (smallEtaleSupport ((etaleModuleForgetAb.{0,0} Λ (V)).obj
      ((DerivedCategory.Plus.homologyFunctor _ i).obj K.obj)))) ≤ (-i).toNat := by
  let M := (DerivedCategory.Plus.homologyFunctor _ i).obj K.obj
  apply constructibleSupport_closure_dimension _ (constructibleModule_smallSupport Λ M (K.property.2 i))
  rintro _ ⟨u,rfl,live⟩
  change residueTrdeg k (π) (u.hom default) ≤ ((-i).toNat : Cardinal)
  by_contra bad
  have high := Cardinal.natCast_add_one_le_iff.mpr (lt_of_not_ge bad)
  exact live (up i u ((-i).toNat+1) (by simpa using high) (by omega))

variable [IsAlgClosed k] (N : ℕ) [NeZero N]
local notation "Λ" => ZMod N
local notation "P" => vectorBoundedConstructible k m (Λ)
local notation "U" => vectorUpperCondition k m (Λ) 0
local notation "I" f:arg => etaleModuleInverseImage.{0,0} Λ f
local notation "H" i:arg => DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} Λ (V)) i

/-- On a smooth integral e-dimensional stratum, the restriction of the
i-th cohomology of every upper-perverse complex has vanishing Ext into
every finite lisse target below twice its guaranteed codimension. -/
theorem vectorUpper_stratum_ext_lisse (hiN : IsUnit (N : k)) {W : Scheme.{0}}
    [IsNoetherian W] [IsIntegral W] (j : W ⟶ (V)) (emb : IsEmbedding j.base)
    (e : ℕ) [SmoothOfRelativeDimension e (j ≫ (π))]
    (K : (P).FullSubcategory) (up : (U) K) (i : ℤ) (hi : i ≤ 0)
    (L : EtaleModules.{0,0} Λ W) (ls : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant
      Λ W.smallEtaleTopology L) (q : ℕ) (hq : q < 2*(e-(-i).toNat)) :
    Subsingleton (Ext.{1} ((I j).obj ((H i).obj K.obj)) L q) := by
  let M := (H i).obj K.obj
  let Z := closure (smallEtaleSupport ((etaleModuleForgetAb.{0,0} Λ (V)).obj M))
  let T : TopologicalSpace.Closeds W := ⟨j.base ⁻¹' Z,isClosed_closure.preimage j.continuous⟩
  have univDim := vectorUpper_supportClosure_dimension k m (Λ) K up i hi
  have maps : (T : Set W).MapsTo j.base Z := fun _ h ↦ h
  apply ext_lisse_vanish_of_support_dimension N k (j ≫ (π)) e hiN L ls (-i).toNat q hq T
    ((emb.restrict maps).isInducing.topologicalKrullDim_le.trans univDim)
  rintro _ ⟨u,rfl,live⟩
  exact subset_closure ⟨u.map j,rfl,fun z ↦ live ((isZero_perverseStalk_pullback_iff (Λ) j u M).mpr z)⟩

end DimensionGrowth.Fourier
