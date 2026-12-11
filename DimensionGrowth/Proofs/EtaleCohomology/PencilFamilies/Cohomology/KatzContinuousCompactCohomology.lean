/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzWittDerivedCompactTower
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Construction.KatzFiniteMilnorComparison

/-! Continuous compact cohomology of the geometric pencil with the Witt
coefficients of its given character, computed by the Milnor triangle. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
namespace DimensionGrowth.Katz.ProjectivePencil
attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Fintype k] {n r : ℕ} (P : ProjectivePencil k n r) (i : ℕ)
    {S : Type} [Field S] [Finite S] [CharP S 2] (ψ : AddChar k S)
    (K : Type) [Field K] [Algebra k K] [IsAlgClosed K]
local notation "D" => P.wittDerivedCompactTower i ψ K
local notation "H" d:arg => DerivedCategory.homologyFunctor (ModuleCat.{1} ℤ_[2]) d
local instance : HasLimitsOfSize.{1,1} (ModuleCat.{1} ℤ_[2]) := ModuleCat.hasLimitsOfSize.{1,1,1,0}
local instance : HasProductsOfShape ℕ (DerivedCategory (ModuleCat.{1} ℤ_[2])) :=
  letI := moduleCountableProducts_exact.{1} (R := ℤ_[2])
  Stacks.DerivedProducts.hasProductsOfShape_derivedCategory (A := ModuleCat.{1} ℤ_[2]) (I := ℕ)

/-- A continuous compact complex for the specified transition maps. -/
def wittContinuousCompact : DerivedCategory (ModuleCat.{1} ℤ_[2]) :=
  (exists_isDerivedLimit (D)).choose

/-- Continuous cohomology in the specified degree of the geometric Witt tower. -/
abbrev wittContinuousCompactGroup (d : ℤ) : ModuleCat.{1} ℤ_[2] :=
  (H d).obj (P.wittContinuousCompact i ψ K)

omit [Finite S] [IsAlgClosed K] in
theorem wittContinuousCompact_isDerivedLimit : IsDerivedLimit (D) (P.wittContinuousCompact i ψ K) :=
  (exists_isDerivedLimit (D)).choose_spec

/-- The projections from any presentation of the derived limit induce isomorphisms
in every positive degree, simultaneously for the same choice of structural map. -/
theorem wittContinuousCompact_milnor (L : DerivedCategory (ModuleCat.{1} ℤ_[2])) (limD : IsDerivedLimit (D) L) :
    ∃ a : L ⟶ ∏ᶜ fun m : ℕ ↦ (D).obj (op m), ∀ d : ℕ,
      ∃ e : (H ((d : ℤ)+1)).obj L ≅ limit ((D) ⋙ (H ((d : ℤ)+1))), ∀ m : ℕ,
        e.hom ≫ limit.π _ (op m) = (H ((d : ℤ)+1)).map (a ≫ Pi.π _ m) := by
  obtain ⟨a,proj⟩ := finiteMilnor_homologyIso (D) L limD
  refine ⟨a,fun d ↦ proj (d+1) (fun m ↦ ?_)⟩
  rw [add_sub_cancel_right]
  have := P.wittTwistedCompactTower_finite K ψ i d m
  exact Finite.of_equiv _ (P.wittCompactLevelDerivedEquiv i ψ K d m).toEquiv

/-- Vanishing in the derived inverse limit on the entire geometric affine
line, for any presentation of the original twisted compact tower. -/
theorem finiteTopVanishes.wittDerivedCompactTwo [NeZero (2 : K)] (all : P.finiteTopVanishes) (nt : ψ ≠ 1)
    (L : DerivedCategory (ModuleCat.{1} ℤ_[2])) (limD : IsDerivedLimit (D) L) : IsZero ((H 2).obj L) := by
  obtain ⟨_,proj⟩ := P.wittContinuousCompact_milnor i ψ K L limD
  obtain ⟨e,_⟩ := proj 1
  apply e.isZero_iff.mpr
  apply isZero_limit_of_forall_isZero
  intro m
  have := all.wittTwistedCompactTwo P i ψ K nt m.unop
  exact ModuleCat.isZero_iff_subsingleton.mpr (P.wittCompactLevelDerivedEquiv i ψ K 2 m.unop).symm.injective.subsingleton

theorem finiteTopVanishes.wittContinuousCompactTwo [NeZero (2 : K)] (all : P.finiteTopVanishes) (nt : ψ ≠ 1) :
    IsZero ((H 2).obj (P.wittContinuousCompact i ψ K)) :=
  all.wittDerivedCompactTwo P i ψ K nt _ (P.wittContinuousCompact_isDerivedLimit i ψ K)

end DimensionGrowth.Katz.ProjectivePencil
