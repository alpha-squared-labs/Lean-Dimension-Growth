/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.FirstCohomologyTowerLimit

/-! Projections of a surjective inverse sequence of modules onto any
prescribed precision. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
namespace DimensionGrowth.CohomologyTower
universe v
variable {R : Type} [CommRing R]
set_option quotPrecheck false

/-- Lift a prescribed value in an arbitrary inverse sequence of modules. -/
theorem projection_surjective_of_maps (T : ℕᵒᵖ ⥤ ModuleCat.{v} R)
    (sur : ∀ n : ℕ, Function.Surjective (T.map (homOfLE n.le_succ).op)) (n : ℕ) :
    Function.Surjective (limit.π T (op n)) := by
  intro x
  let P (j : ℕ) := { z : T.obj (op j) // ∀ h : j ≤ n, z = T.map (homOfLE h).op x }
  have next (j : ℕ) (z : P j) : ∃ w : P (j+1), T.map (homOfLE j.le_succ).op w.val = z.val := by
    by_cases h : j+1 ≤ n
    · refine ⟨⟨T.map (homOfLE h).op x,fun _ ↦ rfl⟩,?_⟩
      have comp := T.map_comp (homOfLE h).op (homOfLE j.le_succ).op
      exact (ConcreteCategory.congr_hom comp x).symm.trans (z.property (j.le_succ.trans h)).symm
    · obtain ⟨w,hw⟩ := sur j z.val
      exact ⟨⟨w,fun hj ↦ (h hj).elim⟩,hw⟩
  let y : ∀ j, P j := Nat.rec ⟨T.map (homOfLE (Nat.zero_le n)).op x,fun _ ↦ rfl⟩
    (fun j z ↦ (next j z).choose)
  have wy (j : ℕ) : T.map (homOfLE j.le_succ).op (y (j+1)).val = (y j).val := (next j (y j)).choose_spec
  let c : Cone T := {
    pt := ModuleCat.of R (ULift.{v} R)
    π := NatTrans.ofOpSequence (F := (Functor.const _).obj (ModuleCat.of R (ULift.{v} R))) (G := T)
      (fun j ↦ ModuleCat.ofHom ((LinearMap.toSpanSingleton R (T.obj (op j)) (y j).val).comp ULift.moduleEquiv.toLinearMap)) (fun j ↦ by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro (b : ULift.{v} R)
        change b.down • (y j).val = T.map (homOfLE j.le_succ).op (b.down • (y (j+1)).val)
        rw [map_smul,wy]) }
  refine ⟨limit.lift T c 1, (ConcreteCategory.congr_hom (limit.lift_π c (op n)) (1:ULift.{v} R)).trans ?_⟩
  change (1:R) • (y n).val = x
  rw [one_smul,(y n).property n.le_refl]
  exact ConcreteCategory.congr_hom (T.map_id (op n)) x

variable {V : ℕ → ModuleCat.{0} R} (r : ∀ n, V (n+1) ⟶ V n)

/-- Lift a prescribed value at any precision to the limit of the sequence
specified by its adjacent transitions. -/
theorem projection_surjective (sur : ∀ n, Function.Surjective (r n)) (n : ℕ) :
    Function.Surjective (limit.π (Functor.ofOpSequence (X := V) r) (op n)) :=
  projection_surjective_of_maps _ (fun i ↦ by
    intro x
    obtain ⟨y, hy⟩ := sur i x
    exact ⟨y, by rw [Functor.ofOpSequence_map_homOfLE_succ]; exact hy⟩) n

end DimensionGrowth.CohomologyTower
