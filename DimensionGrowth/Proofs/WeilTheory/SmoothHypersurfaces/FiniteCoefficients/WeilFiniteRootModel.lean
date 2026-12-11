/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.FiniteCoefficients.WeilFiniteRootImagePullback
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilBoundaryPivotCover

/-! Range and coefficient projection of the finite-root affine model.
These also identify the opens after restricting to the parameter scheme. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.WeilDeformation
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (R : Type) [CommRing R] (m : ℕ) (a : Fin (m+1))
local notation "S₀" => Spec (CommRingCat.of R)
local notation "P₀" => projectiveSpaceOver (m+1) (S₀)
local notation "W₀" => projectiveSpaceOver 1 (P₀)
local notation "U₀" => projectiveSpaceOver.standardChart 1 (P₀) 0
local notation "A₀" => Poly R (m+2)
local notation "c₀" => finiteRootSpatialChart R m a
local notation "v₀" => biprojectiveChart R (m+1) a.succ 0

theorem finiteRootSpatialChart_toBase : (c₀) ≫ ((W₀) ↘ (P₀)) ≫ ((P₀) ↘ (S₀)) = Spec.algebraMap R (A₀) := by
  simp only [finiteRootSpatialChart,biprojectiveChart,affineProjectiveCoordinates,Category.assoc,
    projectiveSpaceOver.affineChart_over_assoc,projectiveSpaceOver.affineChart_over,
    AffineSpace.map_over_assoc,AffineSpace.SpecIso_inv_over_assoc,AffineSpace.SpecIso_inv_over]
  rw [← Spec.map_comp,← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  change finiteRootFlatten R m (C (C r)) = C r
  rw [finiteRootFlatten_C,rename_C]

theorem finiteRootSpatialChart_opensRange : (c₀).opensRange = (v₀).opensRange := by
  have : IsIso (Spec.map (CommRingCat.ofHom (finiteRootFlatten R m).toRingHom)) :=
    inferInstanceAs (IsIso (Scheme.Spec.mapIso (finiteRootFlatten R m).toCommRingCatIso.op).hom)
  exact Scheme.Hom.opensRange_comp_of_isIso ..

variable (r s : ℕ)
local notation "p₀" => (phaseModifiedAmbient R (m+1) r s).hom
local notation "c₁" => finiteRootModifiedSpatialChart R m a r s

theorem finiteRootModifiedSpatialChart_range : (c₁).opensRange = (p₀) ⁻¹ᵁ (v₀).opensRange := by
  let := finiteRootModificationRestrictIso R m r s
  rw [← finiteRootSpatialChart_opensRange R m a]
  ext x
  change (∃ y, (c₁) y = x) ↔ ∃ y, (c₀) y = (p₀) x
  have comm := finiteRootModifiedSpatialChart_over R m a r s
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y,congrArg (fun f : _ ⟶ (W₀) ↦ f y) comm.symm⟩
  · rintro ⟨y,hy⟩
    have hx : (p₀) x ∈ U₀ := by
      obtain ⟨v,hv⟩ := finiteRootSpatialChart_in_rootOpen R m a ⟨y,hy⟩
      exact hv ▸ v.2
    let z : (p₀) ⁻¹ᵁ (U₀) := ⟨x,hx⟩
    let l := IsOpenImmersion.lift (U₀).ι (c₀) (finiteRootSpatialChart_in_rootOpen R m a)
    let z' := inv ((p₀) ∣_ (U₀)) (l y)
    refine ⟨y,?_⟩
    change ((p₀) ⁻¹ᵁ (U₀)).ι z' = ((p₀) ⁻¹ᵁ (U₀)).ι z
    apply congrArg _
    apply ((p₀) ∣_ (U₀)).homeomorph.injective
    apply Subtype.ext
    simp only [Scheme.Hom.homeomorph_apply,morphismRestrict_base_coe]
    change ((c₁) ≫ (p₀)) y = (p₀) x
    rwa [comm]

end DimensionGrowth.WeilDeformation
