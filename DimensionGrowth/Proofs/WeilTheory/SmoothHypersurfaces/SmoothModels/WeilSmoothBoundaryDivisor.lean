/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilBoundaryPivotDescent
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.GlobalPurity
import StacksFrontier.AlgebraicGeometry.Spaces.ReducedClosedSubspace

/-! Canonical intersections on a chart whose boundary has two smooth
local equations. The visible components of the two divisors can be
disconnected; their smooth structures give the required neighbourhoods. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace DimensionGrowth.WeilDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {T S V : Scheme.{0}}

/-- Smoothness of a closed subscheme restricts to any open chart of the ambient. -/
theorem smoothClosed_on_open (D : T.IdealSheafData) (f : T ⟶ S) (u : V ⟶ T)
    [IsOpenImmersion u] [Smooth (D.subschemeι ≫ f)] :
    Smooth ((D.comap u).subschemeι ≫ u ≫ f) := by
  rw [← D.comapIso_hom_fst_assoc, pullback.condition_assoc]
  infer_instance

private theorem component_in_closed_face (U : T.Opens) (i : boundaryIndex U) (A : Closeds T)
    (irr : IsPreirreducible (A : Set T)) (boundary : (A : Set T) ⊆ U.compl)
    (contains : Subtype.val '' i.val ⊆ (A : Set T)) :
    reducedBoundaryComponent U i = Scheme.IdealSheafData.vanishingIdeal A := by
  let r := Set.inclusion boundary
  obtain ⟨z,hz⟩ := i.property.1.nonempty
  have : IrreducibleSpace (A : Set T) := Subtype.irreducibleSpace
    ⟨⟨z.val,contains ⟨z,hz,rfl⟩⟩,irr⟩
  have larger : IsIrreducible (Set.range r) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image r (continuous_inclusion boundary).continuousOn
  have sub : i.val ⊆ Set.range r := by
    intro y hy
    exact ⟨⟨y.val,contains ⟨y,hy,rfl⟩⟩,Subtype.ext rfl⟩
  have maximal := i.property.2 larger sub
  apply congrArg Scheme.IdealSheafData.vanishingIdeal
  apply SetLike.coe_injective
  apply Set.Subset.antisymm contains
  intro y hy
  exact ⟨r ⟨y,hy⟩, maximal ⟨⟨y,hy⟩,rfl⟩, rfl⟩

private theorem component_of_two_closed_faces (U : T.Opens) (A D : T.IdealSheafData)
    [IsReduced A.subscheme] [IsReduced D.subscheme]
    (cov : (U.compl : Set T) = (A.support : Set T) ∪ D.support)
    (ha : IsPreirreducible (A.support : Set T)) (hd : IsPreirreducible (D.support : Set T))
    (i : boundaryIndex U) : reducedBoundaryComponent U i = A ∨ reducedBoundaryComponent U i = D := by
  let C := Subtype.val '' i.val
  have irr : IsPreirreducible C := i.property.1.2.image _ continuous_subtypeVal.continuousOn
  have sub : C ⊆ (U.compl : Set T) := by rintro x ⟨y,_,rfl⟩; exact y.property
  rcases isPreirreducible_iff_isClosed_union_isClosed.mp irr _ _ A.support.isClosed D.support.isClosed (cov ▸ sub) with c | c
  · left
    have inBoundary : (A.support : Set T) ⊆ U.compl := by rw [cov]; exact Set.subset_union_left
    exact (component_in_closed_face U i A.support ha inBoundary c).trans
      (Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme A A.support rfl).symm
  · right
    have inBoundary : (D.support : Set T) ⊆ U.compl := by rw [cov]; exact Set.subset_union_right
    exact (component_in_closed_face U i D.support hd inBoundary c).trans
      (Scheme.IdealSheafData.eq_vanishingIdeal_of_isReduced_subscheme D D.support rfl).symm

private theorem smoothSums_of_preirreducible_faces (U : T.Opens) (f : T ⟶ S) [Smooth f]
    (A D : T.IdealSheafData) [IsReduced A.subscheme] [IsReduced D.subscheme]
    (cov : (U.compl : Set T) = (A.support : Set T) ∪ D.support)
    (ha : IsPreirreducible (A.support : Set T)) (hd : IsPreirreducible (D.support : Set T))
    (first : Smooth (A.subschemeι ≫ f)) (second : Smooth (D.subschemeι ≫ f))
    (both : Smooth ((A ⊔ D).subschemeι ≫ f)) : smoothBoundarySums U f := by
  classical
  intro t
  let B := reducedBoundaryComponent U
  have allowed (s : Finset (boundaryIndex U)) :
      s.sup B = ⊥ ∨ s.sup B = A ∨ s.sup B = D ∨ s.sup B = A ⊔ D := by
    induction s using Finset.induction_on with
    | empty => exact Or.inl rfl
    | insert i s _ ih =>
      simp only [Finset.sup_insert]
      rcases component_of_two_closed_faces U A D cov ha hd i with left | right
      · change B i = A at left
        rcases ih with h | h | h | h <;> simp [left,h]
      · change B i = D at right
        rcases ih with h | h | h | h <;> simp [right,h,sup_comm]
  change Smooth ((t.sup B).subschemeι ≫ f)
  rcases allowed t with h | h | h | h <;> rw [h] <;> infer_instance

private theorem smoothFaceNeighborhood {k : Type} [Field k] (D : T.IdealSheafData)
    (p : D.subscheme ⟶ Spec (.of k)) [Smooth p] (x : T) :
    ∃ W : T.Opens, x ∈ W ∧ IsPreirreducible (W.ι ⁻¹' (D.support : Set T)) := by
  by_cases inside : x ∈ Set.range D.subschemeι
  · obtain ⟨z,rfl⟩ := inside
    obtain ⟨O,op,hz,irr⟩ := exists_isOpen_isIrreducible_of_smooth p z
    obtain ⟨W,hW,eq⟩ := D.subschemeι.isClosedEmbedding.isInducing.isOpen_iff.mp op
    let V : T.Opens := ⟨W,hW⟩
    refine ⟨V, ?_, ?_⟩
    · change z ∈ D.subschemeι ⁻¹' W
      rwa [eq]
    · let Z := D.subschemeι ⁻¹ᵁ V
      have hZ : IsPreirreducible (Z : Set D.subscheme) := by
        change IsPreirreducible (D.subschemeι ⁻¹' W)
        rw [eq]
        exact irr.isPreirreducible
      have : PreirreducibleSpace Z.toScheme := Subtype.preirreducibleSpace hZ
      let j := D.subschemeι ∣_ V
      have full : IsPreirreducible (Set.range j) := by
        rw [← Set.image_univ]
        exact PreirreducibleSpace.isPreirreducible_univ.image j j.continuous.continuousOn
      change IsPreirreducible (V.ι ⁻¹' (D.support : Set T))
      have eqRange : Set.range j = V.ι ⁻¹' (D.support : Set T) := by
        change Set.range (D.subschemeι ∣_ V).base = _
        rw [show ((D.subschemeι ∣_ V).base : _ → _) = (V : Set T).restrictPreimage D.subschemeι from
          morphismRestrict_base D.subschemeι V,Set.range_restrictPreimage,D.range_subschemeι]
        rfl
      exact eqRange ▸ full
  · rw [D.range_subschemeι] at inside
    let W : T.Opens := D.support.compl
    refine ⟨W, inside, ?_⟩
    have empty : W.ι ⁻¹' (D.support : Set T) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro y
      exact y.property
    rw [empty]
    exact isPreirreducible_empty

/-- A smooth chart with two smooth divisors and a smooth scheme-theoretic
intersection satisfies every reduced-component test. -/
theorem smoothBoundarySums_of_two_smooth_divisors {k : Type} [Field k] (U : T.Opens)
    (f : T ⟶ S) (p : S ⟶ Spec (.of k)) [Smooth f] [Smooth p] (A D : T.IdealSheafData)
    (cov : (U.compl : Set T) = (A.support : Set T) ∪ D.support)
    (first : Smooth (A.subschemeι ≫ f)) (second : Smooth (D.subschemeι ≫ f))
    (both : Smooth ((A ⊔ D).subschemeι ≫ f)) : smoothBoundarySums U f := by
  apply smoothBoundarySums_of_ambientOpens
  intro x
  obtain ⟨W₁,h₁,irr₁⟩ := smoothFaceNeighborhood A ((A.subschemeι ≫ f) ≫ p) x
  obtain ⟨W₂,h₂,irr₂⟩ := smoothFaceNeighborhood D ((D.subschemeι ≫ f) ≫ p) x
  let W := W₁ ⊓ W₂
  have one : Smooth ((A.comap W.ι).subschemeι ≫ W.ι ≫ f) := smoothClosed_on_open A f W.ι
  have two : Smooth ((D.comap W.ι).subschemeι ≫ W.ι ≫ f) := smoothClosed_on_open D f W.ι
  have : IsReduced (A.comap W.ι).subscheme := isReduced_of_smooth (((A.comap W.ι).subschemeι ≫ W.ι ≫ f) ≫ p)
  have : IsReduced (D.comap W.ι).subscheme := isReduced_of_smooth (((D.comap W.ι).subschemeι ≫ W.ι ≫ f) ≫ p)
  refine ⟨W,⟨h₁,h₂⟩,smoothSums_of_preirreducible_faces _ _ (A.comap W.ι) (D.comap W.ι) ?_ ?_ ?_ one two ?_⟩
  · rw [Scheme.IdealSheafData.support_comap,Scheme.IdealSheafData.support_comap]
    exact congrArg (fun C : Set T ↦ W.ι ⁻¹' C) cov
  · rw [Scheme.IdealSheafData.support_comap, Closeds.coe_preimage]
    let v := T.homOfLE (show W ≤ W₁ from inf_le_left)
    have h := irr₁.preimage v.isOpenEmbedding
    change IsPreirreducible ((v ≫ W₁.ι) ⁻¹' (A.support : Set T)) at h
    simpa only [v, Scheme.homOfLE_ι] using h
  · rw [Scheme.IdealSheafData.support_comap, Closeds.coe_preimage]
    let v := T.homOfLE (show W ≤ W₂ from inf_le_right)
    have h := irr₂.preimage v.isOpenEmbedding
    change IsPreirreducible ((v ≫ W₂.ι) ⁻¹' (D.support : Set T)) at h
    simpa only [v, Scheme.homOfLE_ι] using h
  · rw [← Scheme.IdealSheafData.comap_sup]
    exact smoothClosed_on_open (A ⊔ D) f W.ι

/-- On a chart where the ambient and the reduced boundary divisor are
smooth over a parameter scheme smooth over a field, all its canonical
boundary intersections are smooth over the given parameter scheme. -/
theorem smoothBoundarySums_of_smooth_complement {k : Type} [Field k]
    (U : T.Opens) (f : T ⟶ S) (p : S ⟶ Spec (.of k)) [Smooth p] [Smooth f]
    (divisor : Smooth ((Scheme.IdealSheafData.vanishingIdeal U.compl).subschemeι ≫ f)) :
    smoothBoundarySums U f := by
  let D := Scheme.IdealSheafData.vanishingIdeal U.compl
  exact smoothBoundarySums_of_two_smooth_divisors U f p D D
    (by rw [Set.union_self]; rfl) divisor divisor (by rwa [sup_idem])

end DimensionGrowth.WeilDeformation
