/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.GenericFibres.FourierPerverseFlatScalarPurity
public import DimensionGrowth.Proofs.Fourier.Perverse.DerivedCategory.FourierPerverseWindowExt
import StacksFrontier.Algebra.Homology.DerivedCategory.BaseChangeBoundedBelow
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.InverseImageNoPunctualSections

/-! The ordinary window of the middle right orthogonal on any smooth
stratum, in every dimension and at every invertible finite precision. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard hasSheafify_over_etaleModules_locallyConstantSections
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [Field k] [PerfectField k] (m N : ℕ) [NeZero N] (hiN : IsUnit (N : k))
variable {A : Type} [CommRing A] [Finite A]
local notation "Λ" => A
local notation "V" => Spec (.of (MvPolynomial (Fin m) k))
local notation "P" => vectorBoundedConstructible k m (Λ)
local notation "U" => vectorUpperCondition k m (Λ) 0
local notation "I" f:arg => etaleModuleInverseImage.{0,0} Λ f
local notation "D" f:arg => etaleModuleDirectImage.{0,0} Λ f

include hiN in
/-- For any smooth integral e-dimensional stratum of affine m-space, an
arbitrary complex of finite lisse cohomology in ordinary degrees
[1-e,0] has derived direct image right orthogonal to the perverse upper
half. The cohomology sheaves may have monodromy and nontrivial extensions. -/
theorem vectorUpper_smoothStratum_lisseWindow_directImage_zero_flat (φ : ZMod N →+* A) (flat : φ.Flat) {W : Scheme.{0}}
    [IsNoetherian W] [IsIntegral W] (j : W ⟶ (V)) (emb : IsEmbedding j.base)
    (e : ℕ) [SmoothOfRelativeDimension e (j ≫ fourierVectorBase k m)]
    (M : DerivedCategory.Plus (EtaleModules.{0,0} Λ W)) (ge : M.IsGE (1-(e:ℤ))) (le : M.IsLE 0)
    (ls : ∀ b : ℤ, 1-(e:ℤ) ≤ b → b ≤ 0 → Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant
      Λ W.smallEtaleTopology ((DerivedCategory.Plus.homologyFunctor _ b).obj M))
    (K : (P).FullSubcategory) (up : (U) K)
    (f : K.obj ⟶ (D j).rightDerivedFunctorPlus.obj M) : f = 0 := by
  let K' := (etaleModuleDerivedInverseImagePlus.{0,0} Λ j).obj K.obj
  let adj := (etaleModuleInverseImageAdj.{0,0} Λ j).rightDerivedFunctorPlus.ofNatIsoLeft
    (I j).rightDerivedFunctorPlusIsoMapDerivedCategoryPlus
  have upper : K'.IsLE 0 := by
    apply (DerivedCategory.Plus.isLE_iff K' 0).mpr
    intro i pos
    obtain ⟨cmp⟩ := nonempty_homology_etaleModuleDerivedInverseImagePlus_iso Λ j K.obj i
    exact ((I j).map_isZero (((DerivedCategory.Plus.isLE_iff K.obj 0).mp
      (vectorUpperCondition_isLE k m (Λ) K 0 up)) i pos)).of_iso cmp
  have zero := window_hom_eq_zero_of_ext (Λ) K' M (1-(e:ℤ)) upper ge le (by
    intro i b hb bi hi
    obtain ⟨cmp⟩ := nonempty_homology_etaleModuleDerivedInverseImagePlus_iso Λ j K.obj i
    exact Stacks.CohomologyVanishing.subsingleton_ext_of_iso_source cmp.symm (i-b).toNat
      (vectorUpper_stratum_ext_lisse_flat k m N φ flat hiN j emb e K up i hi _ (ls b hb (bi.trans hi)) _ (by omega)))
  apply (adj.homEquiv K.obj M).symm.injective
  exact (zero _).trans (zero _).symm

include hiN in
/-- The cyclic-coefficient form of smooth-stratum orthogonality. -/
theorem vectorUpper_smoothStratum_lisseWindow_directImage_zero {W : Scheme.{0}}
    [IsNoetherian W] [IsIntegral W] (j : W ⟶ (V)) (emb : IsEmbedding j.base)
    (e : ℕ) [SmoothOfRelativeDimension e (j ≫ fourierVectorBase k m)]
    (M : DerivedCategory.Plus (EtaleModules.{0,0} (ZMod N) W)) (ge : M.IsGE (1-(e:ℤ))) (le : M.IsLE 0)
    (ls : ∀ b : ℤ, 1-(e:ℤ) ≤ b → b ≤ 0 → Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant
      (ZMod N) W.smallEtaleTopology ((DerivedCategory.Plus.homologyFunctor _ b).obj M))
    (K : (vectorBoundedConstructible k m (ZMod N)).FullSubcategory) (up : vectorUpperCondition k m (ZMod N) 0 K)
    (f : K.obj ⟶ (etaleModuleDirectImage.{0,0} (ZMod N) j).rightDerivedFunctorPlus.obj M) : f = 0 :=
  vectorUpper_smoothStratum_lisseWindow_directImage_zero_flat k m N hiN (RingHom.id _)
    (RingHom.Flat.id _) j emb e M ge le ls K up f

end DimensionGrowth.Fourier
