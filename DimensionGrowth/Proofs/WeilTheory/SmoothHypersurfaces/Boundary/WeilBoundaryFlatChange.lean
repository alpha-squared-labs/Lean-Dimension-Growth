/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilBoundaryModification
public import StacksFrontier.AlgebraicGeometry.Blowup.Transform.FlatBaseChange
public import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.SchemeTheoreticImage

/-! The marked strict transforms and exceptional divisors of the boundary
construction commute with flat pullbacks. This allows their defining
equations to be tested in étale coordinates. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Blowup
namespace DimensionGrowth.WeilDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem totalBoundaryKer {X : Scheme.{0}} (D I : X.IdealSheafData) :
    (blowUpPullbackToBlowUp D.subschemeι I).ker = D.comap (Stacks.Blowup.blowUpToBase I) := by
  let p := Stacks.Blowup.blowUpToBase I
  change (pullback.snd D.subschemeι p).ker = D.comap p
  rw [← Scheme.Hom.ker_comp_of_isIso (pullbackSymmetry p D.subschemeι).hom,
    pullbackSymmetry_hom_comp_snd, Scheme.IdealSheafData.ker_fst_of_isClosedImmersion, D.ker_subschemeι]

private theorem strictBoundaryKer {X : Scheme.{0}} (D I : X.IdealSheafData) :
    strictBoundaryIdeal D I = ((exceptionalPullbackCompl D.subschemeι I).ι ≫ blowUpPullbackToBlowUp D.subschemeι I).ker := by
  rw [strictBoundaryIdeal,Scheme.Hom.ker_comp,Scheme.Hom.ker_comp,strictTransformι,
    Scheme.IdealSheafData.ker_subschemeι,strictTransformIdeal_eq_ker]

/-- The cartesian comparison for the chosen Rees-algebra blowup. -/
theorem flatBoundaryBlowup {X' X : Scheme.{0}} (g : X' ⟶ X) [Flat g] (I : X.IdealSheafData) :
    ∃ h : Stacks.Blowup.blowUp (I.comap g) ⟶ Stacks.Blowup.blowUp I,
      IsPullback (Stacks.Blowup.blowUpToBase (I.comap g)) h g (Stacks.Blowup.blowUpToBase I) := by
  obtain ⟨h,H⟩ := AlgebraicGeometry.exists_isPullback_blowUpToBase_comap g I
  let e := Stacks.Blowup.blowUpIso I
  let e' := Stacks.Blowup.blowUpIso (I.comap g)
  refine ⟨e'.hom ≫ h ≫ e.inv, H.of_iso e'.symm (Iso.refl _) e.symm (Iso.refl _) ?_ ?_ ?_ ?_⟩
  all_goals simp [e,e']
  all_goals rw [Iso.eq_inv_comp, Stacks.Blowup.blowUpIso_hom_comp]

private theorem kernelOfFlatSquare {X' X Y' Y : Scheme.{0}} {i : X ⟶ Y} {i' : X' ⟶ Y'}
    {g : Y' ⟶ Y} {h : X' ⟶ X} [Flat g] [QuasiCompact i] (sq : IsPullback i' h g i) :
    i'.ker = i.ker.comap g := by
  rw [← sq.flip.isoPullback_hom_snd,Scheme.Hom.ker_comp_of_isIso,ker_pullback_snd_eq_comap]

/-- After flat base change the marked exceptional ideal and the marked
strict transform ideal are the inverse images of the original markings. -/
theorem markedBoundaryFlatChange {X' X : Scheme.{0}} (g : X' ⟶ X) [Flat g]
    (D I : X.IdealSheafData) (h : Stacks.Blowup.blowUp (I.comap g) ⟶ Stacks.Blowup.blowUp I)
    (sq : IsPullback (Stacks.Blowup.blowUpToBase (I.comap g)) h g (Stacks.Blowup.blowUpToBase I))
    [QuasiCompact ((exceptionalPullbackCompl D.subschemeι I).ι ≫ blowUpPullbackToBlowUp D.subschemeι I)] :
    Stacks.Blowup.exceptionalIdeal (I.comap g) = (Stacks.Blowup.exceptionalIdeal I).comap h ∧
      strictBoundaryIdeal (D.comap g) (I.comap g) = (strictBoundaryIdeal D I).comap h := by
  let p := Stacks.Blowup.blowUpToBase I
  let p' := Stacks.Blowup.blowUpToBase (I.comap g)
  let j := blowUpPullbackToBlowUp D.subschemeι I
  let j' := blowUpPullbackToBlowUp (D.comap g).subschemeι (I.comap g)
  let U := exceptionalPullbackCompl D.subschemeι I
  let U' := exceptionalPullbackCompl (D.comap g).subschemeι (I.comap g)
  have flat : Flat h := MorphismProperty.of_isPullback sq (inferInstanceAs (Flat g))
  have exc : Stacks.Blowup.exceptionalIdeal (I.comap g) = (Stacks.Blowup.exceptionalIdeal I).comap h := by
    change (I.comap g).comap p' = (I.comap p).comap h
    rw [← Scheme.IdealSheafData.comap_comp,← Scheme.IdealSheafData.comap_comp,sq.w]
  refine ⟨exc,?_⟩
  have kt : j.ker.comap h = j'.ker := by
    rw [totalBoundaryKer,totalBoundaryKer,← Scheme.IdealSheafData.comap_comp,← Scheme.IdealSheafData.comap_comp,sq.w]
  have le : j.ker ≤ (j' ≫ h).ker := by
    rw [Scheme.Hom.ker_comp,Scheme.IdealSheafData.le_map_iff_comap_le,kt]
  let t := IsClosedImmersion.lift j (j' ≫ h) le
  have comm : t ≫ j = j' ≫ h := IsClosedImmersion.lift_fac _ _ _
  have ht := isPullback_of_isClosedImmersion j' j t h comm.symm kt
  have op : t ⁻¹ᵁ U = U' := by
    ext x
    change t x ∉ exceptionalPullbackSet D.subschemeι I ↔ x ∉ exceptionalPullbackSet (D.comap g).subschemeι (I.comap g)
    simp only [exceptionalPullbackSet,Set.mem_preimage,exc,Scheme.IdealSheafData.support_comap,TopologicalSpace.Closeds.coe_preimage]
    change j (t x) ∉ (Stacks.Blowup.exceptionalIdeal I).support ↔ h (j' x) ∉ (Stacks.Blowup.exceptionalIdeal I).support
    rw [← Scheme.Hom.comp_apply,comm]; rfl
  rw [strictBoundaryKer,strictBoundaryKer]
  change (U'.ι ≫ j').ker = (U.ι ≫ j).ker.comap h
  rw [← op]
  exact kernelOfFlatSquare ((isPullback_morphismRestrict t U).flip.paste_horiz ht)

private theorem properNoetherian {Y X : Scheme.{0}} (f : Y ⟶ X) [h : IsProper f] [n : IsNoetherian X] :
    IsNoetherian Y where
  toCompactSpace := @QuasiCompact.compactSpace_of_compactSpace _ _ f inferInstance n.toCompactSpace
  toIsLocallyNoetherian := @LocallyOfFiniteType.isLocallyNoetherian _ _ f h.toLocallyOfFiniteType n.toIsLocallyNoetherian

private instance properBoundaryNoetherian {X : Scheme.{0}} [IsNoetherian X] (I : X.IdealSheafData) :
    IsNoetherian (Stacks.Blowup.blowUp I) := properNoetherian (Stacks.Blowup.blowUpToBase I)

private instance puncturedBoundaryQC {X : Scheme.{0}} [IsNoetherian X] (D I : X.IdealSheafData) :
    QuasiCompact ((exceptionalPullbackCompl D.subschemeι I).ι ≫ blowUpPullbackToBlowUp D.subschemeι I) := by
  have : IsNoetherian (blowUpPullback D.subschemeι I) := properNoetherian (blowUpPullbackToBlowUp D.subschemeι I)
  have : TopologicalSpace.NoetherianSpace (blowUpPullback D.subschemeι I) := inferInstance
  have : TopologicalSpace.NoetherianSpace (exceptionalPullbackCompl D.subschemeι I).toScheme :=
    inferInstanceAs (TopologicalSpace.NoetherianSpace (↥((exceptionalPullbackCompl D.subschemeι I) : Set (blowUpPullback D.subschemeι I))))
  exact quasiCompact_of_noetherianSpace_source _

abbrev pullbackBoundaryModels {X' X : Scheme.{0}} (g : X' ⟶ X) (M' : Over X') (M : Over X) :=
  ∃ h : M'.left ⟶ M.left, IsPullback M'.hom h g M.hom

/-- The entire chosen sequence of blowups, with both markings recomputed
at each stage, commutes with flat base change of a Noetherian ambient
scheme. In particular this applies to all étale coordinate charts. -/
theorem euclideanBoundaryModification_flat {X' X : Scheme.{0}} [IsNoetherian X] (g : X' ⟶ X) [Flat g]
    (D H : X.IdealSheafData) (d q : ℕ) :
    pullbackBoundaryModels g (euclideanBoundaryModification X' (D.comap g) (H.comap g) d q)
      (euclideanBoundaryModification X D H d q) := by
  rw [euclideanBoundaryModification.eq_1 X' _ _ d q, euclideanBoundaryModification.eq_1 X _ _ d q]
  by_cases stop : d = 0 ∨ q = 0
  · simp only [dite_eq_left stop]
    exact ⟨g,IsPullback.id_horiz g⟩
  · simp only [dite_eq_right stop]
    let I := D ⊔ H
    obtain ⟨h,sq⟩ := flatBoundaryBlowup g I
    have : Flat h := MorphismProperty.of_isPullback sq (inferInstanceAs (Flat g))
    by_cases le : d ≤ q
    · simp only [dite_eq_left le]
      rw [← Scheme.IdealSheafData.comap_sup]
      obtain ⟨exc,strict⟩ := markedBoundaryFlatChange g D I h sq
      have nextSq := euclideanBoundaryModification_flat h (strictBoundaryIdeal D I) (Stacks.Blowup.exceptionalIdeal I) d (q-d)
      rw [← exc,← strict] at nextSq
      obtain ⟨t,hp⟩ := nextSq
      exact ⟨t,hp.paste_horiz sq⟩
    · simp only [dite_eq_right le]
      rw [← Scheme.IdealSheafData.comap_sup]
      obtain ⟨exc,strict⟩ := markedBoundaryFlatChange g H I h sq
      have nextSq := euclideanBoundaryModification_flat h (Stacks.Blowup.exceptionalIdeal I) (strictBoundaryIdeal H I) (d-q) q
      rw [← exc,← strict] at nextSq
      obtain ⟨t,hp⟩ := nextSq
      exact ⟨t,hp.paste_horiz sq⟩
termination_by d+q
decreasing_by all_goals omega

/-- On a flat chart, the strict marking is the kernel of the restricted
total divisor on the complement of the exceptional locus. The chart and
the closed total divisor may be given by explicit coordinate rings. -/
theorem strictBoundaryFlatChart {X V Z : Scheme.{0}} [IsNoetherian X] (D I : X.IdealSheafData)
    (s : V ⟶ Stacks.Blowup.blowUp I) [Flat s] (j' : Z ⟶ V) [IsClosedImmersion j']
    (total : (D.comap (s ≫ Stacks.Blowup.blowUpToBase I)) = j'.ker)
    (U' : Z.Opens) (openEq : ∀ z : Z, z ∈ U' ↔ s (j' z) ∉ (Stacks.Blowup.exceptionalIdeal I).support) :
    (strictBoundaryIdeal D I).comap s = (U'.ι ≫ j').ker := by
  let j := blowUpPullbackToBlowUp D.subschemeι I
  let U := exceptionalPullbackCompl D.subschemeι I
  have kt : j.ker.comap s = j'.ker := by
    rw [totalBoundaryKer,← Scheme.IdealSheafData.comap_comp,total]
  have le : j.ker ≤ (j' ≫ s).ker := by
    rw [Scheme.Hom.ker_comp,Scheme.IdealSheafData.le_map_iff_comap_le,kt]
  let t := IsClosedImmersion.lift j (j' ≫ s) le
  have comm : t ≫ j = j' ≫ s := IsClosedImmersion.lift_fac _ _ _
  have sq := isPullback_of_isClosedImmersion j' j t s comm.symm kt
  have eq : t ⁻¹ᵁ U = U' := by
    ext z
    change j (t z) ∉ (Stacks.Blowup.exceptionalIdeal I).support ↔ z ∈ U'
    rw [← Scheme.Hom.comp_apply,comm]
    exact (openEq z).symm
  rw [strictBoundaryKer,← eq]
  exact (kernelOfFlatSquare ((isPullback_morphismRestrict t U).flip.paste_horiz sq)).symm

end DimensionGrowth.WeilDeformation
