/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ArithmeticSpecialization.TopWeightResidualPrecisionFamily
public import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightMonodromyInverseImage

/-! Select any family of degrees, or replace its raw diagrams by
naturally isomorphic ones, while keeping their residual generators. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.ConstantSheaf Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 140000
variable {R : Type} [CommRing R] {X : Scheme.{0}} {I J : Type*} {m : ℕ}
  {D : I → ℕᵒᵖ ⥤ EtaleModules.{0,0} R X}

/-- Restricting the degree indices keeps the same common generators. -/
theorem ResiduallyGeneratedPrecisionFamily.reindex (h : ResiduallyGeneratedPrecisionFamily R m D) (σ : J → I) :
    ResiduallyGeneratedPrecisionFamily R m (D ∘ σ) := by
  obtain ⟨lc,N,T,ann,gen⟩ := h
  exact ⟨fun j t ↦ lc (σ j) t,N,T,ann,fun Q _ _ _ test j t ↦ gen Q test (σ j) t⟩

/-- A base-change or compactification comparison on the original towers
transports the finite generator calculation to the native diagrams. -/
theorem ResiduallyGeneratedPrecisionFamily.of_iso (h : ResiduallyGeneratedPrecisionFamily R m D)
    {E : I → ℕᵒᵖ ⥤ EtaleModules.{0,0} R X} (iso : ∀ i, D i ≅ E i) : ResiduallyGeneratedPrecisionFamily R m E := by
  obtain ⟨lc,N,T,ann,gen⟩ := h
  let P := ftlcProperty X R
  have le (i : I) (t : ℕᵒᵖ) : P ((E i).obj t) :=
    isFiniteTypeLocallyConstant_congr _ R ((iso i).app t) (lc i t)
  refine ⟨le,N,T,ann,fun Q _ _ _ test i t ↦ ?_⟩
  let e : (⟨(D i).obj t,lc i t⟩ : P.FullSubcategory) ≅ ⟨(E i).obj t,le i t⟩ :=
    ObjectProperty.isoMk P ((iso i).app t)
  exact Q.prop_of_iso e (gen Q test i t)

/-- Zero precision diagrams require an empty generating family. -/
theorem ResiduallyGeneratedPrecisionFamily.of_isZero (h : ∀ i t, IsZero ((D i).obj t)) :
    ResiduallyGeneratedPrecisionFamily R m D := by
  let P := ftlcProperty X R
  have lc (i : I) (t : ℕᵒᵖ) : P ((D i).obj t) :=
    isFiniteTypeLocallyConstant_congr _ R (h i t).isoZero.symm (isFiniteTypeLocallyConstant_zero X.smallEtaleTopology R)
  refine ⟨lc,0,Fin.elim0,(fun j ↦ Fin.elim0 j),fun Q _ _ _ _ i t ↦ ?_⟩
  apply Q.prop_of_isZero
  apply (IsZero.iff_id_eq_zero _).2
  apply P.ι.map_injective
  exact (h i t).eq_of_src _ _

attribute [local instance] moduleCat_hasLimitsOfSize etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits

/-- Residual extension generation is preserved by restriction to any
source or parameter chart, including closed restrictions in excision. -/
theorem ResiduallyGeneratedPrecisionFamily.inverseImage [IsNoetherianRing R] (h : ResiduallyGeneratedPrecisionFamily R m D)
    {Y : Scheme.{0}} (v : Y ⟶ X) : ResiduallyGeneratedPrecisionFamily R m
      (fun i ↦ D i ⋙ etaleModuleInverseImage.{0,0} R v) := by
  obtain ⟨lc,N,T,ann,gen⟩ := h
  let P := ftlcProperty X R
  let S := ftlcProperty Y R
  let F := etaleModuleInverseImage.{0,0} R v
  let G := etaleFiniteTypeLocallyConstantModulePullback v R
  have : P.IsWeakSerreClass := isWeakSerreClass_isFiniteTypeLocallyConstantModuleSheaf.{0,1,1} _ _
  have : S.IsWeakSerreClass := isWeakSerreClass_isFiniteTypeLocallyConstantModuleSheaf.{0,1,1} _ _
  have : PreservesFiniteLimits P.ι := ObjectProperty.preservesFiniteLimits_ι_of_isWeakSerreClass _
  have : PreservesFiniteColimits P.ι := ObjectProperty.preservesFiniteColimits_ι_of_isWeakSerreClass _
  have : PreservesFiniteLimits (G ⋙ S.ι) := inferInstanceAs (PreservesFiniteLimits (P.ι ⋙ F))
  have : PreservesFiniteColimits (G ⋙ S.ι) := inferInstanceAs (PreservesFiniteColimits (P.ι ⋙ F))
  have : PreservesFiniteLimits G := preservesFiniteLimits_of_reflects_of_preserves G S.ι
  have : PreservesFiniteColimits G := preservesFiniteColimits_of_reflects_of_preserves G S.ι
  have : F.Additive := Functor.additive_of_preserves_binary_products _
  have : G.Additive := Functor.additive_of_preserves_binary_products _
  refine ⟨fun i t ↦ AlgebraicGeometry.isFiniteTypeLocallyConstant_etaleModuleInverseImage v R _ (lc i t),
    N,fun j ↦ G.obj (T j),fun j ↦ ?_,fun Q _ _ _ test i t ↦ ?_⟩
  · change m • 𝟙 (F.obj (T j).obj) = 0
    rw [←F.map_id,←Functor.map_nsmul,ann j,Functor.map_zero]
  · exact gen (Q.inverseImage G) test i t

end DimensionGrowth.Deligne
