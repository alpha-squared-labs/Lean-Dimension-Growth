/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.Stratification.FourierPerverseStratumCodimension
public import StacksFrontier.Homology.ExtendScalars.Flat
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.CurveTopCompactSupportNoConstantQuotient

/-! Vanishing of Ext with a support bound after flat change of finite coefficients. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
  Topology Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard hasSheafify_over_etaleModules_locallyConstantSections
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable {R A : Type} [CommRing R] [CommRing A] (ρ : R →+* A) {X : Scheme.{0}}
local notation "res" => etaleModuleRestrictScalars ρ X
local notation "ind" => etaleModuleExtendScalars ρ X
local notation "supp" C:arg M:arg => smallEtaleSupport ((etaleModuleForgetAb.{0,0} C X).obj M)

private theorem support_extendScalars_subset (M : EtaleModules.{0,0} R X) :
    (supp A ((ind).obj M)) ⊆ (supp R M) := by
  let E := ModuleCat.extendScalars.{0,0,1} ρ
  have : E.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj.{1} ρ).isLeftAdjoint
  rintro _ ⟨s,rfl,live⟩
  refine ⟨s,rfl,fun z ↦ live ?_⟩
  let Φ := Scheme.pointSmallEtale s.hom
  let forgetR := forget₂ (ModuleCat.{1} R) AddCommGrpCat.{1}
  let forgetA := forget₂ (ModuleCat.{1} A) AddCommGrpCat.{1}
  have : PreservesColimits forgetR := ModuleCat.forget₂PreservesColimitsOfSize.{1,0,1,1} R
  have : PreservesColimits forgetA := ModuleCat.forget₂PreservesColimitsOfSize.{1,0,1,1} A
  let cmpR := (Φ.sheafFiberCompIso forgetR).app M
  have zm : IsZero (Φ.sheafFiber.obj M) :=
    ModuleCat.isZero_iff_subsingleton.mpr (AddCommGrpCat.isZero_iff_subsingleton.mp (z.of_iso cmpR.symm))
  let cmp : Φ.sheafFiber.obj ((ind).obj M) ≅ E.obj (Φ.sheafFiber.obj M) :=
    (Φ.presheafToSheafCompSheafFiberIso (ModuleCat.{1} A)).app (M.obj ⋙ E) ≪≫
      (Φ.presheafFiberCompIso E).app M.obj
  exact (forgetA.map_isZero ((E.map_isZero zm).of_iso cmp)).of_iso
    ((Φ.sheafFiberCompIso forgetA).app ((ind).obj M))

/-- Resolve the supported source by sheaves induced from the base ring.
The kernels of the counits stay on the same support at every step. -/
theorem ext_supported_vanish_of_flatScalarExtension (flat : ρ.Flat) (Z : Set X)
    (L : EtaleModules.{0,0} A X) (bound : ℕ)
    (van : ∀ (M : EtaleModules.{0,0} R X), (supp R M) ⊆ Z →
      ∀ q < bound, Subsingleton (Ext.{1} M ((res).obj L) q))
    (P : EtaleModules.{0,0} A X) (inc : (supp A P) ⊆ Z)
    (q : ℕ) (hq : q < bound) : Subsingleton (Ext.{1} P L q) := by
  let E := ModuleCat.extendScalars.{0,0,1} ρ
  have : PreservesFiniteLimits E := extendScalars_preservesFiniteLimits_of_flat' ρ flat
  have : PreservesFiniteLimits ind := by
    change PreservesFiniteLimits (sheafToPresheaf _ _ ⋙ (Functor.whiskeringRight _ _ _).obj E ⋙ presheafToSheaf _ _)
    infer_instance
  let adj := etaleModuleExtendScalarsAdj ρ X
  have : (ind).Additive := adj.left_adjoint_additive
  have : (ind).IsLeftAdjoint := adj.isLeftAdjoint
  have : (res).Faithful := ⟨fun h ↦ eq_of_etaleModuleRestrictScalars_map_eq ρ h⟩
  induction q generalizing P with
  | zero =>
    have := van _ (show (supp R ((res).obj P)) ⊆ Z from inc) 0 hq
    have : Subsingleton ((res).obj P ⟶ (res).obj L) := (Ext.mk₀_bijective _ _).injective.subsingleton
    have : Subsingleton (P ⟶ L) := (Functor.map_injective res).subsingleton
    exact Ext.homEquiv₀.subsingleton
  | succ q ih =>
    let u := adj.counit.app P
    let S := ShortComplex.mk (kernel.ι u) u (kernel.condition u)
    have seq : S.ShortExact := ⟨ShortComplex.exact_kernel _⟩
    have rs : (supp R ((res).obj P)) ⊆ Z := inc
    have := van _ rs (q+1) hq
    have middle : Subsingleton (Ext.{1} S.X₂ L (q+1)) :=
      (Stacks.ExtAdjunction.extMap_bijective adj ((res).obj P) L (q+1)).surjective.subsingleton
    have sk : (supp A S.X₁) ⊆ Z := by
      rintro _ ⟨s,rfl,live⟩
      apply (support_extendScalars_subset ρ ((res).obj P)).trans rs
      refine ⟨s,rfl,fun z ↦ live ?_⟩
      exact IsZero.of_mono ((smallEtaleStalkAb s.hom).map ((etaleModuleForgetAb.{0,0} A X).map (kernel.ι u))) z
    have low := ih S.X₁ sk (by omega)
    apply subsingleton_of_forall_eq 0
    intro a
    obtain ⟨w,hw⟩ := Ext.contravariant_sequence_exact₃ seq L a (middle.elim _ 0) (n₀ := q) (by omega)
    rw [← hw, low.elim w 0,Ext.comp_zero]

/-- The geometric codimension bound for finite lisse targets over any
finite flat algebra over an invertible cyclic coefficient ring. -/
theorem ext_lisse_vanish_of_support_dimension_flat {N : ℕ} [NeZero N] [Finite A]
    (φ : ZMod N →+* A) (flat : φ.Flat) (k : Type) [Field k] [PerfectField k]
    [IsNoetherian X] [IsIntegral X] (p : X ⟶ Spec (.of k)) (m : ℕ)
    [SmoothOfRelativeDimension m p] (hi : IsUnit (N : k)) (L : EtaleModules.{0,0} A X)
    (loc : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant A X.smallEtaleTopology L)
    (s q : ℕ) (hq : q < 2*(m-s)) (Z : TopologicalSpace.Closeds X)
    (dim : topologicalKrullDim (Z : Set X) ≤ s) (P : EtaleModules.{0,0} A X)
    (inc : (supp A P) ⊆ (Z : Set X)) : Subsingleton (Ext.{1} P L q) := by
  apply ext_supported_vanish_of_flatScalarExtension φ flat (Z : Set X) L (2*(m-s)) _ P inc q hq
  intro M hs n hn
  exact ext_lisse_vanish_of_support_dimension N k p m hi _
    (isFiniteTypeLocallyConstant_restrictScalars_of_finite φ L loc) s n hn Z dim M hs

variable (k : Type) [Field k] [PerfectField k] (m N : ℕ) [NeZero N]
local notation "V" => Spec (.of (MvPolynomial (Fin m) k))
local notation "π" => fourierVectorBase k m

/-- On a smooth integral e-dimensional stratum, the restriction of the
i-th cohomology of every upper-perverse complex has vanishing Ext into
every finite lisse target below twice its guaranteed codimension. -/
theorem vectorUpper_stratum_ext_lisse_flat {A : Type} [CommRing A] [Finite A]
    (φ : ZMod N →+* A) (flat : φ.Flat) (hiN : IsUnit (N : k)) {W : Scheme.{0}}
    [IsNoetherian W] [IsIntegral W] (j : W ⟶ (V)) (emb : IsEmbedding j.base)
    (e : ℕ) [SmoothOfRelativeDimension e (j ≫ (π))]
    (K : (vectorBoundedConstructible k m A).FullSubcategory) (up : vectorUpperCondition k m A 0 K) (i : ℤ) (hi : i ≤ 0)
    (L : EtaleModules.{0,0} A W) (ls : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant
      A W.smallEtaleTopology L) (q : ℕ) (hq : q < 2*(e-(-i).toNat)) :
    Subsingleton (Ext.{1} ((etaleModuleInverseImage.{0,0} A j).obj ((DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} A (V)) i).obj K.obj)) L q) := by
  let M := (DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} A (V)) i).obj K.obj
  let Z := closure (smallEtaleSupport ((etaleModuleForgetAb.{0,0} A (V)).obj M))
  let T : TopologicalSpace.Closeds W := ⟨j.base ⁻¹' Z,isClosed_closure.preimage j.continuous⟩
  have univDim := vectorUpper_supportClosure_dimension k m A K up i hi
  have maps : (T : Set W).MapsTo j.base Z := fun _ h ↦ h
  apply ext_lisse_vanish_of_support_dimension_flat φ flat k (j ≫ (π)) e hiN L ls (-i).toNat q hq T
    ((emb.restrict maps).isInducing.topologicalKrullDim_le.trans univDim)
  rintro _ ⟨u,rfl,live⟩
  exact subset_closure ⟨u.map j,rfl,fun z ↦ live ((isZero_perverseStalk_pullback_iff A j u M).mpr z)⟩

end DimensionGrowth.Fourier
