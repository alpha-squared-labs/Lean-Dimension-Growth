/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.PhaseFamilies.WeilEuclideanStrictModels

/-! The global scheme-theoretic closure in the specified modified plane,
and its affine equations on the actual resolution charts. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.WeilDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {A : Type} [CommRing A]
local notation "P₂" => Spec (CommRingCat.of (Poly A 2))
local notation "End₂" => Poly A 2 →ₐ[A] Poly A 2

/-- The closure of the total divisor over an open of the original ambient
scheme, formed as the kernel of the open part in the modified ambient. -/
def strictIdealOnOpen {X Y : Scheme.{0}} (p : Y ⟶ X) (D : X.IdealSheafData) (U : X.Opens) : Y.IdealSheafData :=
  let j := (D.comap p).subschemeι
  (((j ≫ p) ⁻¹ᵁ U).ι ≫ j).ker

private theorem pullStrictIdealOnOpen {X Y V Z : Scheme.{0}} (p : Y ⟶ X) (D : X.IdealSheafData)
    (U : X.Opens) (s : V ⟶ Y) [Flat s] (j' : Z ⟶ V) [IsClosedImmersion j']
    (total : D.comap (s ≫ p) = j'.ker) (W : Z.Opens) (w : (j' ≫ s ≫ p) ⁻¹ᵁ U = W)
    [QuasiCompact (((((D.comap p).subschemeι ≫ p) ⁻¹ᵁ U).ι) ≫ (D.comap p).subschemeι)] :
    (strictIdealOnOpen p D U).comap s = (W.ι ≫ j').ker := by
  let j := (D.comap p).subschemeι
  let U' := (j ≫ p) ⁻¹ᵁ U
  have k : j.ker.comap s = j'.ker := by
    rw [Scheme.IdealSheafData.ker_subschemeι,← Scheme.IdealSheafData.comap_comp,total]
  have le : j.ker ≤ (j' ≫ s).ker := by
    rw [Scheme.Hom.ker_comp,Scheme.IdealSheafData.le_map_iff_comap_le,k]
  let t := IsClosedImmersion.lift j (j' ≫ s) le
  have comm : t ≫ j = j' ≫ s := IsClosedImmersion.lift_fac _ _ _
  have sq := isPullback_of_isClosedImmersion j' j t s comm.symm k
  have eq : t ⁻¹ᵁ U' = W := by
    change (t ≫ j ≫ p) ⁻¹ᵁ U = W
    rwa [← Category.assoc,comm,Category.assoc]
  rw [← eq]
  let both := (isPullback_morphismRestrict t U').flip.paste_horiz sq
  change (U'.ι ≫ j).ker.comap s = ((t ⁻¹ᵁ U').ι ≫ j').ker
  symm
  rw [← both.flip.isoPullback_hom_snd,Scheme.Hom.ker_comp_of_isIso,ker_pullback_snd_eq_comap]

abbrev planeTorus : (P₂).Opens := PrimeSpectrum.basicOpen ((X 0 : Poly A 2)*X 1)

theorem euclideanPath_torus {d q : ℕ} {v : End₂} (path : EuclideanPath A d q v) :
    (planeMap A v) ⁻¹ᵁ (planeTorus (A := A)) = planeTorus := by
  ext x
  change v (X 0 * X 1) ∉ x.asIdeal ↔ X 0 * X 1 ∉ x.asIdeal
  induction path with
  | terminal => rfl
  | leftLeaf | rightLeaf =>
    simp [boundaryBlowupFirst,boundaryBlowupSecond,x.isPrime.mul_mem_iff_mem_or_mem]
  | leftChild _ _ _ next ih =>
    simpa [boundaryBlowupFirst,map_mul,x.isPrime.mul_mem_iff_mem_or_mem,or_assoc] using ih
  | rightChild _ _ _ next ih =>
    simpa [boundaryBlowupSecond,map_mul,x.isPrime.mul_mem_iff_mem_or_mem,or_assoc] using ih

/-- The ideal sheaf of the global strict transform on the concrete
Euclidean modification of a phase-plane hypersurface. -/
abbrev strictPlaneScheme (d q : ℕ) (f : Poly A 2) :=
  strictIdealOnOpen (planeModification A d q).hom (affineBoundaryIdeal (Ideal.span {f})) planeTorus

private instance qcNoetherianOpenComposite {X Y : Scheme.{0}} [IsNoetherian X] (p : X ⟶ Y) (U : X.Opens) :
    QuasiCompact (U.ι ≫ p) := by
  have : TopologicalSpace.NoetherianSpace U.toScheme :=
    inferInstanceAs (TopologicalSpace.NoetherianSpace (↥(U : Set X)))
  exact quasiCompact_of_noetherianSpace_source _

/-- Actual ideal-sheaf pullback of the global strict closure to a genuine
Euclidean chart, calculated as the torus saturation of the displayed
coordinate equation. -/
theorem strictPlaneScheme_chart [IsNoetherianRing A] {d q : ℕ} {v : End₂} (path : EuclideanPath A d q v)
    (u : P₂ ⟶ (planeModification A d q).left) [IsOpenImmersion u]
    (over : u ≫ (planeModification A d q).hom = planeMap A v) (f : Poly A 2) :
    (strictPlaneScheme d q f).comap u = affineBoundaryIdeal (torusClosureIdeal (v f)) := by
  let M := planeModification A d q
  let p := M.hom
  let D := affineBoundaryIdeal (Ideal.span {f})
  let J := Ideal.span {v f}
  let B := Poly A 2 ⧸ J
  let π := Ideal.Quotient.mk J
  let j := Spec.map (CommRingCat.ofHom π)
  have : IsClosedImmersion j := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  let x : Poly A 2 := X 0*X 1
  let W : (Spec (.of B)).Opens := PrimeSpectrum.basicOpen (π x)
  have total : D.comap (u ≫ p) = j.ker := by
    rw [over,affineBoundaryIdeal_pull,affineBoundaryIdeal_ker,Ideal.mk_ker,Ideal.map_span,Set.image_singleton]
    rfl
  have eq : (j ≫ u ≫ p) ⁻¹ᵁ planeTorus = W := by
    rw [over]
    change j ⁻¹ᵁ ((planeMap A v) ⁻¹ᵁ planeTorus) = W
    rw [euclideanPath_torus path]
    rfl
  have prop : IsProper p := euclideanBoundaryModification_proper _ _ _ d q
  have : IsNoetherian M.left := {
    toIsLocallyNoetherian := @LocallyOfFiniteType.isLocallyNoetherian _ _ p prop.toLocallyOfFiniteType inferInstance
    toCompactSpace := @QuasiCompact.compactSpace_of_compactSpace _ _ p inferInstance inferInstance }
  have : IsNoetherian (D.comap p).subscheme := {
    toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (D.comap p).subschemeι
    toCompactSpace := QuasiCompact.compactSpace_of_compactSpace (D.comap p).subschemeι }
  rw [strictPlaneScheme,pullStrictIdealOnOpen p D planeTorus u j total W eq]
  let loc := algebraMap B (Localization.Away (π x))
  let γ := basicOpenIsoSpecAway (R := .of B) (π x)
  have locEq : γ.hom ≫ Spec.map (CommRingCat.ofHom loc) = W.ι := basicOpenIsoSpecAway_hom_SpecMap _
  rw [← locEq,Category.assoc,Scheme.Hom.ker_comp_of_isIso]
  change (Spec.map (CommRingCat.ofHom loc) ≫ Spec.map (CommRingCat.ofHom π)).ker = _
  rw [← Spec.map_comp]
  exact affineBoundaryIdeal_ker (loc.comp π)

/-- The global scheme-theoretic strict transform is smooth over the
coefficient base, by its cover of smooth affine strict transforms. -/
theorem strictPlaneScheme_smooth {R : Type} [CommRing R] [Algebra R A] [IsNoetherianRing A]
    (d q : ℕ) (f : Poly A 2) (faces : resolvedPlaneFaces R A d q f) :
    Smooth ((strictPlaneScheme d q f).subschemeι ≫ (planeModification A d q).hom ≫ Spec.algebraMap R (Poly A 2)) := by
  let I := strictPlaneScheme d q f
  let p := (planeModification A d q).hom
  let b := Spec.algebraMap R (Poly A 2)
  let F := I.subschemeι ≫ p ≫ b
  have localPiece (y : I.subscheme) : ∃ W : I.subscheme.Opens, y ∈ W ∧ Smooth (W.ι ≫ F) := by
    obtain ⟨v,path,⟨u,op,mem,over⟩,sm⟩ := faces (I.subschemeι y)
    let J := torusClosureIdeal (v f)
    let B := Poly A 2 ⧸ J
    let π := Ideal.Quotient.mk J
    let j := Spec.map (CommRingCat.ofHom π)
    have : IsClosedImmersion j := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
    have k : I.subschemeι.ker.comap u = j.ker := by
      rw [Scheme.IdealSheafData.ker_subschemeι,strictPlaneScheme_chart path u over f,affineBoundaryIdeal_ker,Ideal.mk_ker]
    have le : I ≤ (j ≫ u).ker := by
      rw [Scheme.Hom.ker_comp,Scheme.IdealSheafData.le_map_iff_comap_le]
      exact le_of_eq (by simpa only [Scheme.IdealSheafData.ker_subschemeι] using k)
    let h := IsClosedImmersion.lift I.subschemeι (j ≫ u) (by rw [I.ker_subschemeι]; exact le)
    have comm : h ≫ I.subschemeι = j ≫ u := IsClosedImmersion.lift_fac _ _ _
    have sq := isPullback_of_isClosedImmersion j I.subschemeι h u comm.symm k
    have : IsOpenImmersion h := MorphismProperty.of_isPullback sq op
    have inside : y ∈ h.opensRange := by
      obtain ⟨w,hw⟩ := (IsOpenImmersion.range_pullbackSnd u I.subschemeι).ge mem
      exact ⟨sq.isoPullback.inv w,show (sq.isoPullback.inv ≫ h) w = y by rwa [sq.isoPullback_inv_snd]⟩
    have smB := sm BoundaryFace.plane
    change Algebra.Smooth R (Poly A 2 ⧸ J.map (RingHom.id _)) at smB
    rw [Ideal.map_id] at smB
    have sb : Smooth (Spec.algebraMap R B) := HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr smB)
    have factor : h ≫ F = Spec.algebraMap R B := by
      change h ≫ I.subschemeι ≫ p ≫ b = _
      rw [← Category.assoc,comm,Category.assoc,← Category.assoc u,over]
      change Spec.map (CommRingCat.ofHom π) ≫ Spec.map (CommRingCat.ofHom v.toRingHom) ≫ Spec.map _ = _
      rw [← Spec.map_comp,← Spec.map_comp]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro r
      change π (v (algebraMap R (Poly A 2) r)) = _
      exact congrArg π ((v.restrictScalars R).commutes r)
    refine ⟨h.opensRange,inside,?_⟩
    rw [← h.isoOpensRange_inv_comp,Category.assoc,factor]
    infer_instance
  choose W cover localSmooth using localPiece
  apply IsZariskiLocalAtSource.of_iSup_eq_top (P := @Smooth) W _ localSmooth
  apply top_unique
  intro z _
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨z,cover z⟩

end DimensionGrowth.WeilDeformation
