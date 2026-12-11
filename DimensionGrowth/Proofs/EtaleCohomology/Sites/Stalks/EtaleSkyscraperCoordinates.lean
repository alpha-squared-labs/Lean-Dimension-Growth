/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.Stalks.EtaleSkyscraperFiniteSections

/-! Coordinates of finite-support sections of the small étale
skyscraper coproduct on a quasi-compact test scheme. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] etaleAbelianCoproduct
variable {X : Scheme.{0}} {ι Ω : Type} [Field Ω] [IsSepClosed Ω]
  (p : ι → (Spec (.of Ω) ⟶ X)) (A : ι → AddCommGrpCat.{0})
local notation "D" => fun i ↦ (Scheme.pointSmallEtale (p i)).skyscraperSheaf (A i)
local notation "F" => ∐ (D)

open Classical in
/-- The i-th component on the actual coproduct. -/
def skyscraperCoordinate (i : ι) : F ⟶ (D) i := Sigma.π (D) i

local notation "π" => skyscraperCoordinate p A
local notation "e" => skyscraperSumTruncate p A

theorem coordinate_ι_self (i : ι) : Sigma.ι (D) i ≫ π i = 𝟙 _ := by
  classical
  simp [skyscraperCoordinate]

theorem coordinate_ι_ne {i j : ι} (h : i ≠ j) : Sigma.ι (D) i ≫ π j = 0 := by
  classical
  exact Sigma.ι_π_of_ne _ h

private theorem truncate_insert (s : Finset ι) (i : ι) [DecidableEq ι] (outside : i ∉ s) :
    e (insert i s) = π i ≫ Sigma.ι (D) i + e s := by
  classical
  apply Sigma.hom_ext
  intro j
  rw [Preadditive.comp_add, ← Category.assoc]
  by_cases h : j = i
  · subst j
    rw [coordinate_ι_self]
    simp [skyscraperSumTruncate,outside]
  · rw [coordinate_ι_ne _ _ h]
    simp [skyscraperSumTruncate,h]

/-- Expanding a finite truncation as a finite sum of its coordinates. -/
theorem skyscraperTruncate_apply (U : X.Etale) (s : Finset ι) (z : (F).obj.obj (op U)) :
    (e s).hom.app _ z = ∑ i ∈ s, (Sigma.ι (D) i).hom.app (op U) ((π i).hom.app _ z) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have h : e ∅ = 0 := by
      apply Sigma.hom_ext
      intro j
      simp [skyscraperSumTruncate]
    rw [h,Finset.sum_empty]
    rfl
  | insert i s hi ih =>
    rw [truncate_insert p A s i hi, Finset.sum_insert hi, ← ih]
    rfl

/-- Coordinates determine every section on a quasi-compact test
scheme. Closed points can form an infinite family. -/
theorem skyscraperCoordinates_injective [∀ i, IsClosedImmersion (p i)]
    (distinct : Function.Injective fun i ↦ p i (default : Spec (.of Ω)))
    (U : X.Etale) [CompactSpace U.left] :
    Function.Injective (fun z : (F).obj.obj (op U) ↦ fun i ↦ (π i).hom.app _ z) := by
  intro x y eq
  obtain ⟨s,hs⟩ := skyscraperSum_section_finiteSupport p A distinct U (x-y)
  apply sub_eq_zero.mp
  rw [← hs,skyscraperTruncate_apply]
  apply Finset.sum_eq_zero
  intro i hi
  rw [map_sub, show (π i).hom.app (op U) x = (π i).hom.app _ y from congrFun eq i, sub_self,map_zero]

/-- Finite families of nonzero coordinates lift to a section of the
coproduct. Each projected value is recovered over the same test object. -/
theorem skyscraperSection_of_finiteCoordinates (U : X.Etale) (c : ∀ i, ((D) i).obj.obj (op U))
    (s : Finset ι) (off : ∀ i ∉ s, c i = 0) :
    ∃ z : (F).obj.obj (op U), ∀ i, (π i).hom.app _ z = c i := by
  classical
  refine ⟨∑ j ∈ s, (Sigma.ι (D) j).hom.app (op U) (c j),fun i ↦ ?_⟩
  rw [map_sum]
  have neq (j : ι) (hj : j ≠ i) :
      (π i).hom.app _ ((Sigma.ι (D) j).hom.app (op U) (c j)) = 0 :=
    congrArg (fun m : (D) j ⟶ (D) i ↦ m.hom.app (op U) (c j)) (coordinate_ι_ne p A hj)
  by_cases hi : i ∈ s
  · rw [Finset.sum_eq_single i (fun j _ h ↦ neq j h) (fun h ↦ (h hi).elim)]
    exact congrArg (fun m : (D) i ⟶ (D) i ↦ m.hom.app (op U) (c i)) (coordinate_ι_self p A i)
  · rw [Finset.sum_eq_zero (fun j hj ↦ neq j (fun h ↦ hi (h ▸ hj))),off i hi]

end DimensionGrowth.EtaleCompactSections
