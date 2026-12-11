/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilBiprojectiveBoundary

/-! The actual toric plane over the remaining variables in each chart
of the doubly-infinite locus of the chosen phase compactification. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.WeilDeformation
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (R : Type) [CommRing R] (m : ℕ) (s : Fin (m+1))
local notation "B₀" => Poly R m
local notation "T₀" => Poly R (m+1)

abbrev asUnivariate (A : Type) [CommRing A] : Poly A 1 ≃+* Polynomial A := (uniqueAlgEquiv A (Fin 1)).toRingEquiv

abbrev nestedPlane : Poly (B₀) 2 ≃+* Polynomial (Polynomial (B₀)) := (finSuccEquiv' (B₀) (1 : Fin 2)).toRingEquiv.trans
  (Polynomial.mapEquiv (uniqueAlgEquiv (B₀) (Fin 1)).toRingEquiv)

abbrev nestedProduct : Poly (T₀) 1 ≃+* Polynomial (Polynomial (B₀)) := (asUnivariate (T₀)).trans
  (Polynomial.mapEquiv (finSuccEquiv' R s).toRingEquiv)

/-- Rename the distinguished spatial variable and the root variable to
the two coordinates of the plane, keeping the others in its base. -/
def phasePlaneEquiv : Poly (T₀) 1 ≃+* Poly (B₀) 2 :=
  (nestedProduct R m s).trans (nestedPlane R m).symm

theorem phasePlaneEquiv_marks :
    phasePlaneEquiv R m s (C (X s)) = X 0 ∧ phasePlaneEquiv R m s (X 0) = X 1 := by
  have cancel (f : Poly (T₀) 1) : nestedPlane R m (phasePlaneEquiv R m s f) = nestedProduct R m s f :=
    (nestedPlane R m).apply_symm_apply _
  constructor <;> apply (nestedPlane R m).injective <;> rw [cancel]
  · have h : finSuccEquiv' (B₀) (1 : Fin 2) (X 0) = Polynomial.C (X 0) :=
      finSuccEquiv'_X_succAbove (1 : Fin 2) (0 : Fin 1)
    simp [nestedProduct,nestedPlane,asUnivariate,h,Polynomial.mapEquiv,uniqueAlgEquiv,MvPolynomial.finSuccEquiv'_X_self]
  · simp [nestedProduct,nestedPlane,asUnivariate,Polynomial.mapEquiv,uniqueAlgEquiv,MvPolynomial.finSuccEquiv'_X_self]

variable (i : Fin (m+2)) (j : Fin 2)
local notation "S₀" => Spec (CommRingCat.of R)
local notation "P₀" => projectiveSpaceOver (m+1) (S₀)
local notation "W₀" => projectiveSpaceOver 1 (P₀)
local notation "V₂" => Spec (CommRingCat.of (Poly (B₀) 2))

abbrev phasePlaneChart : V₂ ⟶ W₀ :=
  Spec.map (CommRingCat.ofHom (phasePlaneEquiv R m s).toRingHom) ≫ biprojectiveChart R (m+1) i j
instance : IsOpenImmersion (phasePlaneChart R m s i j) := by
  have : IsIso (Spec.map (CommRingCat.ofHom (phasePlaneEquiv R m s).toRingHom)) :=
    inferInstanceAs (IsIso (Scheme.Spec.mapIso (phasePlaneEquiv R m s).toCommRingCatIso.op).hom)
  unfold phasePlaneChart
  infer_instance

private theorem noetherianProjective {S : Scheme.{0}} [n : IsNoetherian S] (a : ℕ) : IsNoetherian (projectiveSpaceOver a S) := by
  let π := (projectiveSpaceOver a S ↘ S)
  have proper : IsProper π := isProper_projectiveSpaceOver a S
  exact {
    toIsLocallyNoetherian := @LocallyOfFiniteType.isLocallyNoetherian _ _ π proper.toLocallyOfFiniteType n.toIsLocallyNoetherian
    toCompactSpace := @QuasiCompact.compactSpace_of_compactSpace _ _ π inferInstance n.toCompactSpace }

local notation "D∞" => Scheme.IdealSheafData.vanishingIdeal (((W₀) ↘ (P₀)) ⁻¹ᵁ projectiveSpaceOver.standardChart (m+1) (S₀) 0).compl
local notation "H∞" => Scheme.IdealSheafData.vanishingIdeal (projectiveSpaceOver.standardChart 1 (P₀) 0).compl

theorem phasePlaneChart_marks [IsDomain R]
    (spaceInfinity : ((finSuccAboveEquiv i) s).val = 0)
    (rootInfinity : ((finSuccAboveEquiv j) (0 : Fin 1)).val = 0) :
    (D∞).comap (phasePlaneChart R m s i j) = coordinateAxisMark (B₀) 0 ∧
      (H∞).comap (phasePlaneChart R m s i j) = coordinateAxisMark (B₀) 1 := by
  let D := Scheme.IdealSheafData.vanishingIdeal (((W₀) ↘ (P₀)) ⁻¹ᵁ projectiveSpaceOver.standardChart (m+1) (S₀) 0).compl
  let H := Scheme.IdealSheafData.vanishingIdeal (projectiveSpaceOver.standardChart 1 (P₀) 0).compl
  let u := phasePlaneChart R m s i j
  have both := biprojectiveMarkedHyperplanes R (m+1) i j s 0
  dsimp only at both
  rw [spaceInfinity,rootInfinity] at both
  obtain ⟨e₀,e₁⟩ := phasePlaneEquiv_marks R m s
  have dMark : D.comap u = coordinateAxisMark (B₀) 0 := by
    rw [Scheme.IdealSheafData.comap_comp,both.1,affineBoundaryIdeal_pull,Ideal.map_span,Set.image_singleton]
    exact congrArg (fun t : Poly (B₀) 2 ↦ affineBoundaryIdeal (Ideal.span {t})) e₀
  have hMark : H.comap u = coordinateAxisMark (B₀) 1 := by
    rw [Scheme.IdealSheafData.comap_comp,both.2,affineBoundaryIdeal_pull,Ideal.map_span,Set.image_singleton]
    exact congrArg (fun t : Poly (B₀) 2 ↦ affineBoundaryIdeal (Ideal.span {t})) e₁
  exact ⟨dMark,hMark⟩

/-- Along the actual chosen product chart at infinity, the entire global
updated-boundary blowup sequence is cartesian over the ordinary marked
coordinate plane with the remaining affine coordinates in its base. -/
theorem phaseModifiedPlaneChart [IsDomain R] [IsNoetherianRing R] (d q : ℕ)
    (spaceInfinity : ((finSuccAboveEquiv i) s).val = 0)
    (rootInfinity : ((finSuccAboveEquiv j) (0 : Fin 1)).val = 0) :
    pullbackBoundaryModels (phasePlaneChart R m s i j) (planeModification (B₀) d q)
      (phaseModifiedAmbient R (m+1) d q) := by
  have : IsNoetherian (P₀) := noetherianProjective (m+1)
  have : IsNoetherian (W₀) := noetherianProjective 1
  let D := Scheme.IdealSheafData.vanishingIdeal (((W₀) ↘ (P₀)) ⁻¹ᵁ projectiveSpaceOver.standardChart (m+1) (S₀) 0).compl
  let H := Scheme.IdealSheafData.vanishingIdeal (projectiveSpaceOver.standardChart 1 (P₀) 0).compl
  let u := phasePlaneChart R m s i j
  obtain ⟨dMark,hMark⟩ := phasePlaneChart_marks R m s i j spaceInfinity rootInfinity
  have sq := euclideanBoundaryModification_flat u D H d q
  rw [dMark,hMark] at sq
  exact sq

end DimensionGrowth.WeilDeformation
