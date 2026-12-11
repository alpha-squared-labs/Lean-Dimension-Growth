/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilModifiedCoverClosure
import StacksFrontier.AlgebraicGeometry.Morphisms.Closure.ImmersionImage

/-! The spatial finite chart of the modified Artin–Schreier compactification.
Finiteness of the monic cover makes every point above this chart interior,
including after base change of the coefficient space. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
namespace DimensionGrowth.WeilDeformation
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem interior_over_proper_chart {X C P U : Scheme} (j : X ⟶ C)
    [IsOpenImmersion j] [IsDominant j] (g : C ⟶ P) [IsSeparated g]
    (u : U ⟶ P) [IsOpenImmersion u] (f : X ⟶ U) [IsProper f]
    (commutes : j ≫ g = f ≫ u) : j.opensRange = g ⁻¹ᵁ u.opensRange := by
  let l := pullback.lift j f commutes
  let a := pullback.fst g u
  let b := pullback.snd g u
  have ha : l ≫ a = j := pullback.lift_fst ..
  have hb : l ≫ b = f := pullback.lift_snd ..
  have : IsProper (l ≫ b) := hb ▸ inferInstanceAs (IsProper f)
  have : IsProper l := IsProper.of_comp l b
  have : IsDominant (l ≫ a) := ha ▸ inferInstanceAs (IsDominant j)
  have : IsDominant l := IsDominant.of_comp_of_isOpenImmersion l a
  have : Surjective l := surjective_of_isDominant_of_isClosed_range l l.isClosedMap.isClosed_range
  have : IsOpenImmersion (l ≫ a) := ha ▸ inferInstanceAs (IsOpenImmersion j)
  have : IsOpenImmersion l := IsOpenImmersion.of_comp l a
  have : IsIso l := isIso_of_isOpenImmersion_of_opensRange_eq_top l
    (TopologicalSpace.Opens.ext (Set.range_eq_univ.mpr l.surjective))
  have eq : (l ≫ a).opensRange = g ⁻¹ᵁ u.opensRange := by
    rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Hom.opensRange_pullbackFst]
  simpa only [ha] using eq

variable (R : Type) [CommRing R] (n d q : ℕ)
private theorem phaseCoverImmersion_spatial (h : Polynomial (Poly R n)) :
    phaseCoverImmersion R n h ≫ (projectiveSpaceOver 1 _ ↘ projectiveSpaceOver n (Spec (.of R))) =
      Spec.algebraMap (Poly R n) (AdjoinRoot h) ≫ phaseSpatialChart R n := by
  simp only [phaseCoverImmersion,Category.assoc,projectiveSpaceOver.affineChart_over,
    AffineSpace.map_over,AffineSpace.SpecIso_inv_over_assoc]
  rw [← Spec.map_comp_assoc]
  congr 1
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change AdjoinRoot.mk h ((MvPolynomial.uniqueAlgEquiv (Poly R n) (Fin 1))
    (algebraMap (Poly R n) (Poly (Poly R n) 1) x)) = _
  rw [AlgEquiv.commutes]
  rfl

variable [IsNoetherianRing R]

local instance modifiedImmersionQuasiCompact (h : Polynomial (Poly R n)) :
    QuasiCompact (modifiedCoverImmersion R n d q h) := quasiCompact_of_noetherianSpace_source _

/-- The dense open in the actual modified closure is exactly the inverse
image of the spatial affine chart, for every monic root equation. -/
theorem modifiedCoverInterior_spatialChart (h : Polynomial (Poly R n)) (monic : h.Monic) :
    let i := modifiedCoverImmersion R n d q h
    let S := Spec (.of R)
    let P := projectiveSpaceOver n S
    let g := i.imageι ≫ (phaseModifiedAmbient R n d q).hom ≫ (projectiveSpaceOver 1 P ↘ P)
    i.toImage.opensRange = g ⁻¹ᵁ (projectiveSpaceOver.standardChart n S 0) := by
  intro i S P g
  let f := Spec.algebraMap (Poly R n) (AdjoinRoot h)
  let u := phaseSpatialChart R n
  have : IsOpenImmersion u := by dsimp [u,phaseSpatialChart]; infer_instance
  have : IsFinite f := IsFinite.SpecMap_iff _ |>.mpr ((RingHom.finite_algebraMap).mpr monic.finite_adjoinRoot)
  have : QuasiCompact i := quasiCompact_of_noetherianSpace_source _
  have := isSchemeTheoreticallyDominant_toImage_of_quasiCompact i
  have sp := isProper_projectiveSpaceOver n S
  have : LocallyOfFiniteType (P ↘ S) := sp.toLocallyOfFiniteType
  have : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian (P ↘ S)
  have rp := isProper_projectiveSpaceOver 1 P
  have : LocallyOfFiniteType (projectiveSpaceOver 1 P ↘ P) := rp.toLocallyOfFiniteType
  have : IsLocallyNoetherian (projectiveSpaceOver 1 P) := LocallyOfFiniteType.isLocallyNoetherian (projectiveSpaceOver 1 P ↘ P)
  have : IsProper (phaseModifiedAmbient R n d q).hom := euclideanBoundaryModification_proper _ _ _ _ _
  have : IsSeparated g := by dsimp [g]; infer_instance
  have commutes : i.toImage ≫ g = f ≫ u := by
    dsimp only [g]
    rw [Scheme.Hom.toImage_imageι_assoc]
    exact (modifiedCoverImmersion_comp_assoc R n d q h _).trans (phaseCoverImmersion_spatial R n h)
  have range : u.opensRange = projectiveSpaceOver.standardChart n S 0 := by
    dsimp only [u, phaseSpatialChart]
    rw [Scheme.Hom.opensRange_comp_of_isIso, projectiveSpaceOver.opensRange_affineChart]
  rw [← range]
  exact interior_over_proper_chart i.toImage g u f commutes

/-- Projection of the modified compactification to projective spatial coordinates. -/
abbrev modifiedSpatialProjection (h : Polynomial (Poly R n)) :
    (modifiedCoverCompactification R n d q h).space ⟶ projectiveSpaceOver n (Spec (.of R)) :=
  (modifiedCoverImmersion R n d q h).imageι ≫ (phaseModifiedAmbient R n d q).hom ≫
    (projectiveSpaceOver 1 _ ↘ projectiveSpaceOver n (Spec (.of R)))

open Stacks.ArtinSchreier
variable (k : Type) [Field k] [Fintype k] (m b : ℕ)
local notation "R₁" => CoeffRing k (m+1) (b+1)
local notation "A₁" => Poly (R₁) (m+1)
local notation "F₁" => universalPhase k (m+1) (b+1)
local notation "J₁" => modifiedCoverCompactification (R₁) (m+1) (b+1) (Fintype.card k) (poly k (F₁))

/-- The spatial coordinates on the actual compactification over the smooth parameter open. -/
abbrev universalModifiedSpatialProjection : (universalModifiedCompactification k m b).space ⟶
    projectiveSpaceOver (m+1) (Spec (.of (R₁))) :=
  pullback.fst (J₁).toBase (parameterOpen k m b).ι ≫
    modifiedSpatialProjection (R₁) (m+1) (b+1) (Fintype.card k) (poly k (F₁))

/-- All boundary points lie over the spatial hyperplane at infinity, including
on the specified smooth parameter base. -/
theorem universalModifiedInterior_spatialChart :
    (universalModifiedCompactification k m b).immersion.opensRange =
      universalModifiedSpatialProjection k m b ⁻¹ᵁ
        (projectiveSpaceOver.standardChart (m+1) (Spec (.of (R₁))) 0) := by
  let g := Spec.algebraMap (R₁) (A₁)
  let u := (parameterOpen k m b).ι
  let e := coverHom k (A₁) (F₁)
  let sq := (IsPullback.of_hasPullback e (pullback.fst g u)).paste_vert (IsPullback.of_hasPullback g u)
  let j := J₁
  have chart : j.immersion.opensRange =
      modifiedSpatialProjection (R₁) (m+1) (b+1) (Fintype.card k) (poly k (F₁)) ⁻¹ᵁ
        projectiveSpaceOver.standardChart (m+1) (Spec (.of (R₁))) 0 :=
    modifiedCoverInterior_spatialChart _ _ _ _ _ (monic_poly k (F₁))
  have cart := CompactificationOf.isPullback_baseChange sq j
  have range : (j.baseChange sq).immersion.opensRange =
      (pullback.fst j.toBase u) ⁻¹ᵁ j.immersion.opensRange := by
    have eq : (cart.isoPullback.hom ≫ pullback.snd j.immersion (pullback.fst j.toBase u)).opensRange =
        (pullback.fst j.toBase u) ⁻¹ᵁ j.immersion.opensRange := by
      rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Hom.opensRange_pullbackSnd]
    simpa only [cart.isoPullback_hom_snd] using eq
  exact range.trans (congrArg (fun V ↦ (pullback.fst j.toBase u) ⁻¹ᵁ V) chart)

end DimensionGrowth.WeilDeformation
