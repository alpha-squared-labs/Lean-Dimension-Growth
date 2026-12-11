/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Cohomology.WeilReciprocalPhaseImage

/-! Actual open toric charts covering the inverse image of the reciprocal
root pivot in Deligne's modified ambient scheme. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.WeilDeformation
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] (m d q : ℕ)
local notation "B₀" => Poly R m
local notation "A₂" => Poly (B₀) 2
local notation "p₀" => (phaseModifiedAmbient R (m+1) d q).hom

theorem reciprocalPivotAtlas (i : Fin (m+1)) (x : (phaseModifiedAmbient R (m+1) d q).left)
    (mem : (p₀) x ∈ (biprojectiveChart R (m+1) i.succ 1).opensRange) :
    ∃ (v : A₂ →ₐ[B₀] A₂), EuclideanPath (B₀) d q v ∧
      ∃ u : Spec (.of (A₂)) ⟶ (phaseModifiedAmbient R (m+1) d q).left,
        IsOpenImmersion u ∧ x ∈ Set.range u ∧
        u ≫ (p₀) = planeMap (B₀) v ≫ phasePlaneChart R m 0 i.succ 1 := by
  let g := phasePlaneChart R m 0 i.succ 1
  have iso : IsIso (Spec.map (CommRingCat.ofHom (phasePlaneEquiv R m 0).toRingHom)) :=
    inferInstanceAs (IsIso (Scheme.Spec.mapIso (phasePlaneEquiv R m 0).toCommRingCatIso.op).hom)
  have gm : (p₀) x ∈ Set.range g := by
    change (p₀) x ∈ (phasePlaneChart R m 0 i.succ 1).opensRange
    change (p₀) x ∈ (Spec.map (CommRingCat.ofHom (phasePlaneEquiv R m 0).toRingHom) ≫
      biprojectiveChart R (m+1) i.succ 1).opensRange
    rwa [Scheme.Hom.opensRange_comp_of_isIso]
  obtain ⟨h,sq⟩ := phaseModifiedPlaneChart R m 0 i.succ 1 d q (Fin.succ_succAbove_zero i) rfl
  have : IsOpenImmersion h := MorphismProperty.of_isPullback (P:=@IsOpenImmersion) sq inferInstance
  obtain ⟨w,hw⟩ := (IsOpenImmersion.range_pullbackSnd g (p₀)).ge gm
  let y := sq.isoPullback.inv w
  have eq : h y = x := by
    change (sq.isoPullback.inv ≫ h) w = x
    rwa [sq.isoPullback_inv_snd]
  obtain ⟨v,path,u,ou,⟨z,hz⟩,chart⟩ := euclideanPlaneAtlas (B₀) d q y
  refine ⟨v,path,u ≫ h,inferInstance,⟨z,?_⟩,?_⟩
  · change h (u z) = x
    rwa [hz]
  · rw [Category.assoc,←sq.w,←Category.assoc,chart]

end DimensionGrowth.WeilDeformation
