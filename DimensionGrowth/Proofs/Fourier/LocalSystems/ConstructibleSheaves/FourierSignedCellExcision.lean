/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.OpenClosedTriangle
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Constructible.WeakSerre.FiniteTypeLocallyConstant
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocallyConstantWeakSerre
public import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LocallyConstantExtensions
import StacksFrontier.CategoryTheory.Abelian.SerreClass.WeakInverseImage

/-! Excision for the actual signed complex on a source split by finitely
many open tests. Every leaf is integrated over the same parameter scheme. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits etaleModuleRestriction_preservesFiniteLimits
  etaleModuleRestriction_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (Λ : Type) [CommRing Λ] [IsNoetherianRing Λ] {S V : Scheme.{0}} (g : V ⟶ S)
local notation "sh" X:arg => EtaleModules.{0,0} Λ X
local notation "D" X:arg => DerivedCategory.Plus (sh X)
local notation "H" i:arg => DerivedCategory.Plus.homologyFunctor (sh S) i
local notation "P" => ObjectProperty.inverseImage (IsFiniteTypeLocallyConstantModuleSheaf.{0,1,0} V.smallEtaleTopology Λ)
  (etaleModuleInverseImage.{0,0} Λ g)
local notation "res" u:arg => (etaleModuleRestriction.{0,0} Λ u).mapDerivedCategoryPlus
local notation "iv" v:arg => (etaleModuleInverseImage.{0,0} Λ v).mapDerivedCategoryPlus
local notation "comp" f:arg j:arg => derivedLowerShriek.{0,0} f j Λ

private theorem lisseOn_of_openClosed {X U Z : Scheme.{0}} (f : X ⟶ S) [QuasiCompact f]
    (j : CompactificationOf (Over.mk f)) (K : D X) (u : U ⟶ X) [IsOpenImmersion u]
    (v : Z ⟶ X) [IsClosedImmersion v] (outside : Set.range u.base = (Set.range v.base)ᶜ)
    (ho : ∀ i, P ((H i).obj ((comp (u ≫ f) (j.restrictOpen u)).obj ((res u).obj K))))
    (hc : ∀ i, P ((H i).obj ((comp (v ≫ f) (j.restrictClosed v)).obj ((iv v).obj K)))) :
    ∀ i, P ((H i).obj ((comp f j).obj K)) := by
  let L : ObjectProperty (sh V) := IsFiniteTypeLocallyConstantModuleSheaf.{0,1,0} V.smallEtaleTopology Λ
  have : L.IsWeakSerreClass := isWeakSerreClass_isFiniteTypeLocallyConstantModuleSheaf _ _
  have : (P).IsWeakSerreClass := ObjectProperty.isWeakSerreClass_inverseImage L _
  obtain ⟨a,b,c,tri⟩ := exists_distTriang_derivedLowerShriek_openClosed_plus Λ j u v outside K
  let T := DerivedCategory.Plus.ι.mapTriangle.obj (Triangle.mk a b c)
  have ht : T ∈ distTriang _ := tri
  intro i
  have eq : i-1+1 = i := by omega
  exact ObjectProperty.prop_mid_of_exact₄ (ObjectProperty.prop_obj₂_of_exact (P))
    (DerivedCategory.HomologySequence.δ_comp T ht (i-1) i eq)
    (by simp only [← Functor.map_comp,comp_distTriang_mor_zero₁₂ _ ht,Functor.map_zero])
    (DerivedCategory.HomologySequence.comp_δ T ht i (i+1) rfl)
    (DerivedCategory.HomologySequence.exact₁ T ht (i-1) i eq)
    (DerivedCategory.HomologySequence.exact₂ T ht i)
    (DerivedCategory.HomologySequence.exact₃ T ht i (i+1) rfl) (hc _) (ho _) (hc _) (ho _)

/-- The reduced subscheme on the complement of a cell test. -/
abbrev signedCellClosedComplement {X : Scheme.{0}} (O : X.Opens) :=
  Scheme.IdealSheafData.vanishingIdeal (⟨(O : Set X)ᶜ,O.isOpen.isClosed_compl⟩ : TopologicalSpace.Closeds X)

include g in
/-- The leaf tests restrict the original complex to each sequence of
open loci and their reduced closed complements and take the actual compact push. -/
def lisseCompactOnCells : (n : ℕ) → {X : Scheme.{0}} → [TopologicalSpace.NoetherianSpace X] →
    (f : X ⟶ S) → (j : CompactificationOf (Over.mk f)) → D X → (Fin n → X.Opens) → Prop
  | 0, _, _, f, j, K, _ => ∀ i, P ((H i).obj ((comp f j).obj K))
  | n+1, _, _, f, j, K, W =>
    let u := (W 0).ι
    let v := (signedCellClosedComplement (W 0)).subschemeι
    letI : TopologicalSpace.NoetherianSpace (W 0).toScheme :=
      (IsPreimmersion.isEmbedding u).isInducing.noetherianSpace
    letI : TopologicalSpace.NoetherianSpace (signedCellClosedComplement (W 0)).subscheme :=
      (IsPreimmersion.isEmbedding v).isInducing.noetherianSpace
    lisseCompactOnCells n (u ≫ f) (j.restrictOpen u) ((res u).obj K) (fun i ↦ u ⁻¹ᵁ W i.succ) ∧
      lisseCompactOnCells n (v ≫ f) (j.restrictClosed v) ((iv v).obj K) (fun i ↦ v ⁻¹ᵁ W i.succ)

/-- Lissity of the compact cohomology sheaves on the actual cells implies
lissity of the whole compact cohomology over the chosen parameter chart.
The localization triangles retain all connecting morphisms. -/
theorem lisseCompact_of_cells (n : ℕ) {X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X]
    (f : X ⟶ S) (j : CompactificationOf (Over.mk f)) (K : D X) (W : Fin n → X.Opens)
    (cells : lisseCompactOnCells Λ g n f j K W) : ∀ i, P ((H i).obj ((comp f j).obj K)) := by
  induction n generalizing X with
  | zero => exact cells
  | succ n ih =>
    let O := W 0
    let v := (signedCellClosedComplement O).subschemeι
    let : TopologicalSpace.NoetherianSpace O.toScheme :=
      (IsPreimmersion.isEmbedding O.ι).isInducing.noetherianSpace
    let : TopologicalSpace.NoetherianSpace (signedCellClosedComplement O).subscheme :=
      (IsPreimmersion.isEmbedding v).isInducing.noetherianSpace
    have outside : Set.range O.ι.base = (Set.range v.base)ᶜ := by
      rw [O.range_ι,Scheme.IdealSheafData.range_subschemeι_vanishingIdeal]
      exact (compl_compl _).symm
    exact lisseOn_of_openClosed Λ g f j K O.ι v outside
      (ih _ _ _ _ cells.1) (ih _ _ _ _ cells.2)

end DimensionGrowth.Fourier
