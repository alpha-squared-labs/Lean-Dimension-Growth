/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Cohomology.WeilReciprocalPhaseTerminal

/-! Structure morphism and distinguished opens on the Euclidean affine
charts of the global modified biprojective scheme. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.WeilDeformation
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (R : Type) [CommRing R] (m : ℕ) (a : Fin (m+1))
local notation "S₀" => Spec (.of R)
local notation "P₀" => projectiveSpaceOver (m+1) (S₀)
local notation "W₀" => projectiveSpaceOver 1 (P₀)
local notation "B₀" => Poly R m
local notation "A₂" => Poly (B₀) 2
local notation "c₀" => phasePlaneChart R m 0 a.succ 1
local notation "U₀" => projectiveSpaceOver.standardChart 1 (P₀) 0
local notation "V₀" => ((W₀) ↘ (P₀)) ⁻¹ᵁ projectiveSpaceOver.standardChart (m+1) (S₀) 0
variable (d q : ℕ)
local notation "M₀" => (phaseModifiedAmbient R (m+1) d q).left
local notation "p₀" => (phaseModifiedAmbient R (m+1) d q).hom

theorem reciprocalPhasePlane_toBase :
    (c₀) ≫ ((W₀) ↘ (P₀)) ≫ ((P₀) ↘ (S₀)) = Spec.map (CommRingCat.ofHom (C.comp C)) := by
  simp only [phasePlaneChart,biprojectiveChart,affineProjectiveCoordinates,Category.assoc,
    projectiveSpaceOver.affineChart_over_assoc,projectiveSpaceOver.affineChart_over,
    AffineSpace.map_over_assoc,AffineSpace.SpecIso_inv_over_assoc,AffineSpace.SpecIso_inv_over]
  rw [←Spec.map_comp,←Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext (phasePlaneEquiv_constants (R:=R) (m:=m))

private theorem chartOpens {A : Type} [CommRing A] {Y : Scheme} (f : Spec (.of A) ⟶ Y)
    (U : Y.Opens) (x : A) (mark : (Scheme.IdealSheafData.vanishingIdeal U.compl).comap f = affineBoundaryIdeal (Ideal.span {x})) :
    f ⁻¹ᵁ U = PrimeSpectrum.basicOpen x := by
  have eq := congrArg (fun I : (Spec (.of A)).IdealSheafData ↦ (I.support : Set (Spec (.of A)))) mark
  rw [Scheme.IdealSheafData.support_comap,affineBoundaryIdeal_support,PrimeSpectrum.zeroLocus_span] at eq
  apply SetLike.ext'
  rw [PrimeSpectrum.basicOpen_eq_zeroLocus_compl]
  exact (compl_compl ((f ⁻¹ᵁ U).carrier)).symm.trans (congrArg (fun t : Set (PrimeSpectrum A) ↦ tᶜ) eq)

theorem reciprocalPhaseChart_opens [IsDomain R] {v : A₂ →ₐ[B₀] A₂}
    (u : Spec (.of (A₂)) ⟶ M₀) (chart : u ≫ (p₀) = planeMap (B₀) v ≫ (c₀)) :
    (u ≫ (p₀)) ⁻¹ᵁ (V₀) = PrimeSpectrum.basicOpen (v (X 0)) ∧
    (u ≫ (p₀)) ⁻¹ᵁ (U₀) = PrimeSpectrum.basicOpen (v (X 1)) := by
  obtain ⟨z,w⟩ := phasePlaneChart_marks R m 0 a.succ 1 (Fin.succ_succAbove_zero a) rfl
  rw [chart]
  constructor
  · rw [Scheme.Hom.comp_preimage,chartOpens (c₀) (V₀) _ z,SpecMap_preimage_basicOpen]; rfl
  · rw [Scheme.Hom.comp_preimage,chartOpens (c₀) (U₀) _ w,SpecMap_preimage_basicOpen]; rfl

end DimensionGrowth.WeilDeformation
