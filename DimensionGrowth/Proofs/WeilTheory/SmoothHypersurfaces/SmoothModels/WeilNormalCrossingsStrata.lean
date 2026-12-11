/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Cohomology.WeilCoverStrataEstimate

/-! Passing from the smooth proper intersections of the irreducible
boundary divisors to the compact cohomology dévissage of Weil I (8.10). -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.WeilDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S T : Scheme.{0}} {ι : Type} (B : ι → T.IdealSheafData) (f : T ⟶ S)

/-- The open obtained by removing the listed boundary components. -/
def boundaryComplement : List ι → T.Opens
  | [] => ⊤
  | i :: l => (B i).support.compl ⊓ boundaryComplement l

/-- Smoothness and properness on all intersections of the selected
components, including the ambient scheme for the empty intersection.
A closed component is intersected by scheme-theoretic pullback. -/
def smoothProperIntersections : List ι → {X : Scheme.{0}} → (X ⟶ T) → Prop
  | [], _, g => Smooth (g ≫ f) ∧ IsProper (g ≫ f)
  | i :: l, _, g => smoothProperIntersections l g ∧
      smoothProperIntersections l (pullback.snd (B i).subschemeι g ≫ g)

private theorem noetherianOfProper {X S : Scheme.{0}} (g : X ⟶ S) [n : IsNoetherian S] [h : IsProper g] :
    IsNoetherian X where
  toCompactSpace := @QuasiCompact.compactSpace_of_compactSpace _ _ g inferInstance n.toCompactSpace
  toIsLocallyNoetherian := @LocallyOfFiniteType.isLocallyNoetherian _ _ g h.toLocallyOfFiniteType n.toIsLocallyNoetherian

private theorem smoothProperOfIntersections (l : List ι) {X : Scheme.{0}} (g : X ⟶ T)
    (h : smoothProperIntersections B f l g) : Smooth (g ≫ f) ∧ IsProper (g ≫ f) := by
  induction l with
  | nil => exact h
  | cons i l ih => exact ih h.1

/-- Removing the boundary components one at a time gives the required
stratification whenever the ambient and every multiple intersection are
smooth and proper over the base. -/
theorem strataOfSmoothProperIntersections [IsNoetherian S] (l : List ι)
    {X : Scheme.{0}} (g : X ⟶ T) (h : smoothProperIntersections B f l g) :
    SmoothProperStrata S ((g ⁻¹ᵁ boundaryComplement B l).ι ≫ g ≫ f) := by
  induction l generalizing X with
  | nil =>
    obtain ⟨hs,hp⟩ := h
    let : Smooth (g ≫ f) := hs
    let : IsProper (g ≫ f) := hp
    simp only [boundaryComplement,Scheme.Hom.preimage_top]
    rw [← Scheme.topIso_hom]
    exact .smoothProper _
  | cons i l ih =>
    let U := g ⁻¹ᵁ boundaryComplement B l
    let V := g ⁻¹ᵁ boundaryComplement B (i::l)
    have le : V ≤ U := fun _ hx ↦ hx.2
    let u := X.homOfLE le
    let p := pullback.snd (B i).subschemeι g
    let v := p ∣_ U
    obtain ⟨hs,hp⟩ := smoothProperOfIntersections B f l g h.1
    let : Smooth (g ≫ f) := hs
    let : IsProper (g ≫ f) := hp
    have : IsNoetherian X := noetherianOfProper (g ≫ f)
    have : IsLocallyNoetherian X := IsNoetherian.toIsLocallyNoetherian
    have : LocallyOfFiniteType (g ≫ f) := hp.toLocallyOfFiniteType
    have : IsSeparated (g ≫ f) := hp.toIsSeparated
    have : QuasiCompact (g ≫ f) := quasiCompact_of_noetherianSpace_source _
    have ambient := ih g h.1
    have closed := ih (p ≫ g) h.2
    have cover : Set.range u.base = (Set.range v.base)ᶜ := by
      ext a
      have ran : Set.range p = g ⁻¹' ((B i).support : Set T) :=
        (Scheme.Pullback.range_snd _ _).trans (congrArg (fun t ↦ g ⁻¹' t) (B i).range_subschemeι)
      change (∃ b : V, u b = a) ↔ ¬ (∃ b : (p ⁻¹ᵁ U), v b = a)
      constructor
      · rintro ⟨b,rfl⟩ ⟨c,eq⟩
        have eq' : p c.val = b.val := (morphismRestrict_base_coe p U c).symm.trans ((congrArg Subtype.val eq).trans (X.homOfLE_apply le b))
        have bad : b.val ∈ Set.range p := ⟨c.val,eq'⟩
        rw [ran] at bad
        exact b.property.1 bad
      · intro absent
        have out : a.val ∉ Set.range p := by
          rintro ⟨b,eq⟩
          exact absent ⟨⟨b,show p b ∈ U from eq ▸ a.property⟩,Subtype.ext ((morphismRestrict_base_coe p U _).trans eq)⟩
        exact ⟨⟨a.val,(show a.val ∈ V from ⟨fun x ↦ out (ran.symm ▸ x),a.property⟩)⟩,Subtype.ext (X.homOfLE_apply le _)⟩
    have closed' : SmoothProperStrata S (v ≫ U.ι ≫ g ≫ f) := by
      simpa only [v,U,Scheme.Hom.comp_preimage,morphismRestrict_ι_assoc,Category.assoc] using closed
    have strata := SmoothProperStrata.removeClosed (U.ι ≫ g ≫ f) u v cover ambient closed'
    simpa only [u,Scheme.homOfLE_ι_assoc] using strata

/-- Transport a stratification along an isomorphism of its open source. -/
theorem SmoothProperStrata.ofSourceIso {X Y : Scheme.{0}} {p : X ⟶ S}
    (h : SmoothProperStrata S p) (e : Y ≅ X) : SmoothProperStrata S (e.hom ≫ p) := by
  induction h generalizing Y with
  | smoothProper f => exact .smoothProper _
  | removeClosed f u v cmp ha hc _ _ =>
    rw [← Category.assoc]
    apply SmoothProperStrata.removeClosed f (e.hom ≫ u) v _ ha hc
    simpa only [Scheme.Hom.comp_base,TopCat.coe_comp,Set.range_comp,Set.range_eq_univ.mpr e.hom.surjective,
      Set.image_univ] using cmp

/-- To prove the local constancy in (8.10), it suffices to exhibit the
original cover as the indicated open in a smooth proper relative model
with smooth proper multiple boundary intersections. -/
theorem strataOfBoundaryCompactification [IsNoetherian S] (l : List ι)
    (good : smoothProperIntersections B f l (𝟙 T))
    {Y : Scheme.{0}} (p : Y ⟶ S) (e : Y ≅ (boundaryComplement B l).toScheme)
    (triangle : e.hom ≫ (boundaryComplement B l).ι ≫ f = p) : SmoothProperStrata S p := by
  have strata := strataOfSmoothProperIntersections B f l (𝟙 T) good
  simp only [Scheme.Hom.id_preimage,Category.id_comp] at strata
  exact triangle ▸ strata.ofSourceIso e

end DimensionGrowth.WeilDeformation
