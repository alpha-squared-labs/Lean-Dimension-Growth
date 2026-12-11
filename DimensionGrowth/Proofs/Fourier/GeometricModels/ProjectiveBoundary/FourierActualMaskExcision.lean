/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierSignedCellExcision
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalCellDirectImage

/-! Full-mask tests on the exact sequence of open restrictions and reduced
closed complements used by the compact excision tree. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.ConstantSheaf Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits etaleModuleRestriction_preservesFiniteLimits
  etaleModuleRestriction_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A complete open/closed test profile, on all underlying scheme points. -/
def signedOpenMask {X : Scheme.{0}} {n : ℕ} (W : Fin n → X.Opens) (a : Fin n → Bool) : Set X :=
  {x | ∀ i, x ∈ W i ↔ a i = true}

private theorem range_mask_step {X A V : Scheme.{0}} {n : ℕ} (W : Fin (n+1) → X.Opens) (b : Bool)
    (e : A ⟶ X) (inside : ∀ x : X, x ∈ Set.range e ↔ (x ∈ W 0 ↔ b = true))
    (c : V ⟶ A) (m : Fin n → Bool) (img : Set.range c = signedOpenMask (fun i ↦ e ⁻¹ᵁ W i.succ) m) :
    Set.range (c ≫ e) = signedOpenMask W (Fin.cons b m) := by
  ext x
  constructor
  · rintro ⟨v,rfl⟩
    have first := (inside (e (c v))).mp (Set.mem_range_self _)
    have tail : c v ∈ signedOpenMask (fun i ↦ e ⁻¹ᵁ W i.succ) m := img ▸ Set.mem_range_self v
    exact Fin.cases (by simpa using first) (fun i ↦ by simpa using tail i)
  · intro all
    obtain ⟨a,ha⟩ := (inside x).mpr (by simpa using all 0)
    have tail : a ∈ signedOpenMask (fun i ↦ e ⁻¹ᵁ W i.succ) m := fun i ↦ by
      change e a ∈ W i.succ ↔ m i = true
      simpa only [ha,Fin.cons_succ] using all i.succ
    obtain ⟨v,hv⟩ := img.ge tail
    exact ⟨v,(congrArg e hv).trans ha⟩

variable (Λ : Type) [CommRing Λ] {S Z : Scheme.{0}} (g : Z ⟶ S)
local notation "sh" X:arg => EtaleModules.{0,0} Λ X
local notation "D" X:arg => DerivedCategory.Plus (sh X)
local notation "H" i:arg => DerivedCategory.Plus.homologyFunctor (sh S) i
local notation "single" X:arg => DerivedCategory.Plus.singleFunctor (sh X) 0
local notation "pb" u:arg => etaleModuleInverseImage.{0,0} Λ u
local notation "P" => ObjectProperty.inverseImage (IsFiniteTypeLocallyConstantModuleSheaf.{0,1,0} Z.smallEtaleTopology Λ) (pb g)
local notation "lc" v:arg J:arg N:arg i:arg => (P) ((H i).obj ((derivedLowerShriek.{0,0} v J Λ).obj N))

/-- The leaves of the actual recursive excision are the reduced immersions
with the complete mask. The compactification, source coefficient and
parameter map are transported through every step of the recursion. -/
theorem lisseCompactOnCells_of_fullMasks (n : ℕ) {X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X] [IsReduced X]
    (f : X ⟶ S) (j : CompactificationOf (Over.mk f)) (W : Fin n → X.Opens) (F : sh X) (K : D X)
    (singleIso : K ≅ (single X).obj F)
    (leaf : ∀ (a : Fin n → Bool) (V : Scheme.{0}) [IsReduced V] (u : V ⟶ X) [IsImmersion u],
      Set.range u = signedOpenMask W a → ∀ (v : V ⟶ S), v = u ≫ f →
        ∀ (J : CompactificationOf (Over.mk v)) (L : D V) (_ : L ≅ (single V).obj ((pb u).obj F)) (i : ℤ), lc v J L i) :
    lisseCompactOnCells Λ g n f j K W := by
  induction n generalizing X with
  | zero =>
    have all : Set.range (𝟙 X : X ⟶ X) = signedOpenMask W Fin.elim0 := by
      ext x
      exact ⟨fun _ i ↦ i.elim0,fun _ ↦ ⟨x,rfl⟩⟩
    exact leaf Fin.elim0 X (𝟙 X) all f (Category.id_comp _).symm j K
      (singleIso ≪≫ (single X).mapIso ((etaleModuleInverseImageIdIso.{0,0} Λ X).app F).symm)
  | succ n ih =>
    let O := W 0
    let V := (signedCellClosedComplement O).subscheme
    let v := (signedCellClosedComplement O).subschemeι
    have : IsReduced O.toScheme := isReduced_of_isOpenImmersion O.ι
    have : IsReduced V := inferInstanceAs (IsReduced (signedCellClosedComplement O).subscheme)
    have : TopologicalSpace.NoetherianSpace O.toScheme := O.ι.isOpenEmbedding.isInducing.noetherianSpace
    have : TopologicalSpace.NoetherianSpace V := (IsPreimmersion.isEmbedding v).isInducing.noetherianSpace
    have step {A : Scheme.{0}} [IsReduced A] [TopologicalSpace.NoetherianSpace A] (e : A ⟶ X) [IsImmersion e]
        (b : Bool) (inside : ∀ x : X, x ∈ Set.range e ↔ (x ∈ W 0 ↔ b = true))
        (J : CompactificationOf (Over.mk (e ≫ f))) (L : D A) (cmp : L ≅ (single A).obj ((pb e).obj F)) :
        lisseCompactOnCells Λ g n (e ≫ f) J L (fun i ↦ e ⁻¹ᵁ W i.succ) := by
      apply ih _ J _ _ L cmp
      intro m Y _ c _ img z fac jY M em i
      exact leaf (Fin.cons b m) Y (c ≫ e) (range_mask_step W b e inside c m img) z
        (by simpa only [Category.assoc] using fac) jY M
        (em ≪≫ (single Y).mapIso (etaleModuleInverseImageCompObjIso Λ c e F).symm) i
    constructor
    · let R := etaleModuleRestriction.{0,0} Λ O.ι
      apply step O.ι true (fun x ↦ by simp only [Scheme.Opens.range_ι,iff_true]; rfl)
      exact R.mapDerivedCategoryPlus.mapIso singleIso ≪≫ (Stacks.DerivedFunctor.exactMapDerivedCategoryPlusSingle R 0).app F ≪≫
        (single O.toScheme).mapIso ((etaleModuleInverseImageRestrictionIso Λ O.ι).app F).symm
    · apply step v false (fun x ↦ by
        change x ∈ Set.range (signedCellClosedComplement O).subschemeι ↔ _
        rw [Scheme.IdealSheafData.range_subschemeι_vanishingIdeal]
        simp [O])
      exact (pb v).mapDerivedCategoryPlus.mapIso singleIso ≪≫
        (Stacks.DerivedFunctor.exactMapDerivedCategoryPlusSingle (pb v) 0).app F

end DimensionGrowth.Fourier
