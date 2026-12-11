/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.MovingPencils.MovingPencilFrameSegments

/-! Identify each consecutive tangential run in the geometric
effective frame with a complement to the next intrinsic pencil space. -/

public noncomputable section
open Module Submodule
namespace DimensionGrowth

variable {k : Type} [Field k] {m r : ℕ}

/-- Project to the tangential variables in the effective model. -/
@[expose] def pencilTangentProjection (E : Vec k (m+2) ≃ₗ[k] Vec k m × Vec k 2) :
    Vec k (m+2) →ₗ[k] Vec k m := (LinearMap.fst k _ _).comp E.toLinearMap

theorem pencilTangentProjection_map (E : Vec k (m+2) ≃ₗ[k] Vec k m × Vec k 2)
    (V : Submodule k (Vec k m)) : (pencilTangentLift E V).map (pencilTangentProjection E)=V := by
  ext a
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ((mem_pencilTangentLift E V x).mp hx).2
  · intro ha
    let x := E.symm (a,0)
    have hit : E x=(a,0) := E.apply_symm_apply _
    refine ⟨x,(mem_pencilTangentLift E V x).mpr ?_,congrArg Prod.fst hit⟩
    rw [hit]
    exact ⟨rfl,ha⟩

/-- Projecting an adapted group of tangential columns preserves its
independence and gives a direct complement to U inside V. -/
theorem pencilTangentProjection_segment (E : Vec k (m+2) ≃ₗ[k] Vec k m × Vec k 2)
    (U V : Submodule k (Vec k m)) (y : Fin r → Vec k (m+2)) (ind : LinearIndependent k y)
    (disj : Disjoint (span k (Set.range y)) (pencilTangentLift E U))
    (total : span k (Set.range y) ⊔ pencilTangentLift E U=pencilTangentLift E V) :
    let z (i) := (E (y i)).1
    (∀ i,(E (y i)).2=0) ∧ LinearIndependent k z ∧ Disjoint (span k (Set.range z)) U ∧
      span k (Set.range z) ⊔ U=V := by
  intro z
  let C := span k (Set.range y)
  let L := pencilTangentProjection E
  have inside : C≤pencilTangentLift E V := total ▸ le_sup_left
  have normal (x) (hx : x∈C) := ((mem_pencilTangentLift E V x).mp (inside hx)).1
  have zero : Disjoint C L.ker := by
    apply Submodule.disjoint_def.mpr
    intro x hx dead
    apply E.injective
    exact (Prod.ext (show (E x).1=0 from dead) (normal x hx)).trans E.map_zero.symm
  have image : span k (Set.range z)=C.map L := by
    change span k (Set.range (L ∘ y))=C.map L
    rw [Set.range_comp,←map_span]
  refine ⟨fun i ↦ normal _ (subset_span (Set.mem_range_self i)),ind.map zero,?_,?_⟩
  · rw [image]
    apply Submodule.disjoint_def.mpr
    rintro _ ⟨x,hx,rfl⟩ hu
    have van := Submodule.disjoint_def.mp disj x hx ((mem_pencilTangentLift E U x).mpr ⟨normal x hx,hu⟩)
    rw [van,map_zero]
  · rw [image,←pencilTangentProjection_map E U,←Submodule.map_sup,show C ⊔ pencilTangentLift E U=_ from total,
      pencilTangentProjection_map]

/-- The two initial columns project to an actual normal basis. -/
theorem pencilNormalProjection_segment (E : Vec k (m+2) ≃ₗ[k] Vec k m × Vec k 2)
    (y : Fin 2 → Vec k (m+2)) (ind : LinearIndependent k y)
    (disj : Disjoint (span k (Set.range y)) (pencilTangentLift E ⊤)) :
    LinearIndependent k (fun i ↦ (E (y i)).2) := by
  let L := (LinearMap.snd k (Vec k m) (Vec k 2)).comp E.toLinearMap
  have ker : L.ker=pencilTangentLift E ⊤ := by
    ext v
    rw [mem_pencilTangentLift]
    exact ⟨fun h ↦ ⟨h,trivial⟩,And.left⟩
  exact ind.map (f:=L) (ker.symm ▸ disj)

end DimensionGrowth
