/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierExtensionLevelFlatness
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierFlatCoefficientAdjunction
import all DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CompactSupports.DeligneCompactExtensionBasis
import Mathlib.CategoryTheory.Sites.PreservesSheafification

/-! A finite free coefficient extension followed by restriction is a finite
sum of copies of the identity on the étale site. We retain natural
injections and projections so that the splitting passes to complexes. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
open scoped TensorProduct ChangeOfRings
namespace DimensionGrowth.Fourier
attribute [local instance] moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] {d : ℕ}
local notation "ρ" => algebraMap R S
local notation "F" => ModuleCat.extendScalars.{0,0,1} (ρ) ⋙ ModuleCat.restrictScalars.{1} (ρ)
variable (b : Module.Basis (Fin d) R S)

private def basisInclusion (i : Fin d) : 𝟭 (ModuleCat.{1} R) ⟶ (F) where
  app M := Deligne.basisColumn b M i
  naturality X Y f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change Deligne.basisColumn b Y i (f x) = ((F).map f) (Deligne.basisColumn b X i x)
    rw [Deligne.basisColumn_apply,Deligne.basisColumn_apply]
    rfl

private def basisProjection (i : Fin d) : (F) ⟶ 𝟭 (ModuleCat.{1} R) where
  app M := Deligne.coordinateProjection b M i
  naturality X Y f := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add,hu,hv]
    | tmul s m => exact (f.hom.map_smul (b.equivFun (show S from s) i) m).symm

private theorem sum_basisProjection_inclusion :
    ∑ i : Fin d, basisProjection b i ≫ basisInclusion b i = 𝟙 (F) := by
  apply NatTrans.ext
  funext M
  rw [NatTrans.app_sum]
  exact Deligne.coordinates_total b M

private theorem basisColumn_retraction (i : Fin d) :
    basisInclusion b i ≫ basisProjection b i = 𝟙 _ := by
  apply NatTrans.ext
  funext M
  exact (Deligne.basisColumn_coordinate b M i i).trans (ite_eq_left rfl)

include b in
/-- A realization of the identity of the restricted extension as a finite
sum of composites through the original étale module sheaf, natural in the
sheaf. It applies to arbitrary module sheaves. -/
theorem exists_freeCoefficientSplitting (X : Scheme.{0}) :
    let H := etaleModuleExtendScalars ρ X ⋙ etaleModuleRestrictScalars ρ X
    ∃ (u : Fin d → (𝟭 (EtaleModules.{0,0} R X) ⟶ H)) (v : Fin d → (H ⟶ 𝟭 _)),
      (∀ i, u i ≫ v i = 𝟙 _) ∧ ∑ i, v i ≫ u i = 𝟙 H := by
  let J := X.smallEtaleTopology
  let C := ModuleCat.{1} R
  let A := EtaleModules.{0,0} R X
  let W := Functor.whiskeringRight X.Etaleᵒᵖ C C
  let pre := sheafToPresheaf J C
  let post := presheafToSheaf J C
  let T := W ⋙ (Functor.whiskeringLeft A _ _).obj pre ⋙ (Functor.whiskeringRight A _ _).obj post
  let G := etaleModuleExtendScalars ρ X ⋙ etaleModuleRestrictScalars ρ X
  let e₀ : T.obj (𝟭 C) ≅ 𝟭 A := asIso (sheafificationAdjunction J C).counit
  let e₁ : T.obj (F) ≅ G := Functor.isoWhiskerLeft
    (pre ⋙ (Functor.whiskeringRight X.Etaleᵒᵖ C _).obj (ModuleCat.extendScalars.{0,0,1} ρ))
    (sheafComposeNatIso J (ModuleCat.restrictScalars.{1} ρ)
      (sheafificationAdjunction J (ModuleCat.{1} S)) (sheafificationAdjunction J C))
  refine ⟨fun i ↦ e₀.inv ≫ T.map (basisInclusion b i) ≫ e₁.hom,
    fun i ↦ e₁.inv ≫ T.map (basisProjection b i) ≫ e₀.hom,?_⟩
  have : T.Additive := by dsimp [T,W,post]; infer_instance
  constructor
  · intro i
    simp only [Category.assoc,Iso.hom_inv_id_assoc,← T.map_comp_assoc]
    rw [basisColumn_retraction b i,T.map_id,Category.id_comp,Iso.inv_hom_id]
  simp only [Category.assoc,Iso.hom_inv_id_assoc,← T.map_comp_assoc]
  rw [← Preadditive.comp_sum,← Preadditive.sum_comp,← T.map_sum,sum_basisProjection_inclusion,
    T.map_id,Category.id_comp,Iso.inv_hom_id]

end DimensionGrowth.Fourier
