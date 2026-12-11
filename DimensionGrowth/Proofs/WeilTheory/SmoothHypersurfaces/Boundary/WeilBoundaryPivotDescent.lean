/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilBoundaryIntersectionIdeals
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.SmoothModels.WeilReducedBoundaryRestriction
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilBoundaryPivotCover

/-! Descent of the actual WEIL1 boundary test to the two root charts over
each nonzero spatial pivot. Only ideals of the components visible on a chart
are needed. The entire original affine chart is discharged by interior smoothness. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace DimensionGrowth.WeilDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S T V : Scheme.{0}}

/-- Check the morphism on the closed subscheme of an ideal using opens of
its ambient. The local scheme is formed by pulling back the ideal. -/
theorem smoothClosed_of_ambientOpens (D : T.IdealSheafData) (f : T ⟶ S)
    (cover : ∀ x : T, ∃ W : T.Opens, x ∈ W ∧ Smooth ((D.comap W.ι).subschemeι ≫ W.ι ≫ f)) :
    Smooth (D.subschemeι ≫ f) := by
  choose W mem sm using cover
  let chart (x : T) := D.subschemeι ⁻¹ᵁ W x
  apply IsZariskiLocalAtSource.of_iSup_eq_top (P := @Smooth) chart
  · apply top_unique
    intro x _
    exact Opens.mem_iSup.mpr ⟨D.subschemeι x, mem (D.subschemeι x)⟩
  · intro x
    let sq := isPullback_morphismRestrict D.subschemeι (W x)
    let e := sq.isoPullback ≪≫ (D.comapIso (W x).ι).symm
    have left : e.hom ≫ (D.comap (W x).ι).subschemeι = D.subschemeι ∣_ W x := by
      simp only [e,Iso.trans_hom,Iso.symm_hom,Category.assoc,
        Scheme.IdealSheafData.comapIso_inv_subschemeι,sq.isoPullback_hom_fst]
    have eq : (chart x).ι ≫ D.subschemeι ≫ f =
        e.hom ≫ (D.comap (W x).ι).subschemeι ≫ (W x).ι ≫ f := by
      rw [← Category.assoc e.hom, left, morphismRestrict_ι_assoc]
    rw [eq]
    have := sm x
    infer_instance

/-- Pullback of a finite intersection of global reduced boundary components
either misses an open chart or is a finite intersection of its reduced components. -/
theorem boundarySum_on_open (u : V ⟶ T) [IsOpenImmersion u] (U : T.Opens)
    (t : Finset (boundaryIndex U)) :
    ((t.sup (reducedBoundaryComponent U)).comap u) = ⊤ ∨
      ∃ s : Finset (boundaryIndex (u ⁻¹ᵁ U)),
        (t.sup (reducedBoundaryComponent U)).comap u = s.sup (reducedBoundaryComponent (u ⁻¹ᵁ U)) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact Or.inr ⟨∅, by simp⟩
  | insert i t _ ih =>
    rw [Finset.sup_insert,Scheme.IdealSheafData.comap_sup]
    rcases ih with miss | ⟨s,hs⟩
    · exact Or.inl (by simp [miss])
    · rcases reducedBoundaryComponent_on_open u U i with absent | ⟨j,hj⟩
      · exact Or.inl (by simp [absent])
      · exact Or.inr ⟨insert j s, by rw [Finset.sup_insert,hj,hs]⟩

/-- The local tests are indexed just by the reduced components of the local
boundary. An empty local boundary requires only smoothness of its ambient. -/
def smoothBoundarySums (U : T.Opens) (f : T ⟶ S) : Prop :=
  ∀ t : Finset (boundaryIndex U), Smooth ((t.sup (reducedBoundaryComponent U)).subschemeι ≫ f)

theorem smoothBoundarySums_interior (U : T.Opens) (f : T ⟶ S) (sm : Smooth (U.ι ≫ f)) :
    smoothBoundarySums (U.ι ⁻¹ᵁ U) (U.ι ≫ f) := by
  classical
  intro t
  have empty : t = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i _
    obtain ⟨x,-⟩ := i.property.1.nonempty
    exact x.property x.val.property
  rw [empty,Finset.sup_empty]
  infer_instance

theorem smoothBoundarySums_of_ambientOpens (U : T.Opens) (f : T ⟶ S)
    (cover : ∀ x : T, ∃ W : T.Opens, x ∈ W ∧ smoothBoundarySums (W.ι ⁻¹ᵁ U) (W.ι ≫ f)) :
    smoothBoundarySums U f := by
  intro t
  apply smoothClosed_of_ambientOpens
  intro x
  obtain ⟨W,hx,check⟩ := cover x
  refine ⟨W,hx,?_⟩
  rcases boundarySum_on_open W.ι U t with miss | ⟨s,hs⟩
  · rw [miss]
    infer_instance
  · rw [hs]
    exact check s

variable (k : Type) [Field k] [Fintype k] (m b : ℕ)
local notation "M₁" => universalModifiedCompactification k m b

/-- Smoothness of every intersection in the actual compactification follows
from its finite-root and infinite-root tests over the nonzero spatial pivots. -/
theorem universalBoundarySmooth_of_pivotSums
    (checks : ∀ (i : Fin (m+1)) (j : Fin 2), let W := universalBoundaryPivot k m b i j
      smoothBoundarySums (W.ι ⁻¹ᵁ (M₁).immersion.opensRange) (W.ι ≫ (M₁).toBase)) :
    universalBoundarySmooth k m b := by
  let U := (M₁).immersion.opensRange
  apply smoothIntersections_of_finiteSums
  intro t _
  refine smoothBoundarySums_of_ambientOpens U (M₁).toBase ?_ t
  intro x
  by_cases inside : x ∈ U
  · exact ⟨U,inside,smoothBoundarySums_interior U _ (modifiedInteriorSmooth k m b)⟩
  · obtain ⟨i,j,h⟩ := universalBoundaryPivot_cover k m b x inside
    exact ⟨_,h,checks i j⟩

/-- Deligne's smooth-leading-form estimate from the local boundary equations
alone, over the finite fields and tame degrees that occur in its deformation. -/
theorem smoothLeadingFormSum_of_pivotSums
    (checks : ∀ (K : Type) [Field K] [Fintype K] (a d : ℕ),
      2 ≤ a+1 → 3 ≤ d+1 → (d+1).Coprime (ringChar K) →
      ∀ (i : Fin (a+1)) (j : Fin 2), let W := universalBoundaryPivot K a d i j
      let M := universalModifiedCompactification K a d
      smoothBoundarySums (W.ι ⁻¹ᵁ M.immersion.opensRange) (W.ι ≫ M.toBase)) :
    Claim.smoothLeadingFormSum :=
  smoothLeadingFormSum_of_universalBoundarySmooth fun K _ _ a d ha hd cop ↦
    universalBoundarySmooth_of_pivotSums K a d (checks K a d ha hd cop)

end DimensionGrowth.WeilDeformation
