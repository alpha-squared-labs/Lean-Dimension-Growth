/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierBoundaryCurveLocalization

/-! The next pivot open pulls back in the schematic closure to its actual
open stratum in the original closed locus, with the induced scheme structure. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {Z V X : Scheme.{0}} (i : Z ⟶ V) [IsClosedImmersion i]
    (j : V ⟶ X) [IsOpenImmersion j] [QuasiCompact (i ≫ j)] (O : V.Opens)
local notation "a" => (i ⁻¹ᵁ O).ι
local notation "A" => j ''ᵁ O
local notation "h" => i ≫ j
local notation "t" => (h).toImage
local notation "e" => (h).imageι

/-- The restriction of the compactification boundary square to an arbitrary
next pivot open. In particular, it introduces no points at infinity. -/
theorem schematicPivotOpenSquare :
    IsPullback ((i ∣_ O) ≫ (j.isoImage O).hom) ((a) ≫ (t)) (A).ι (e) := by
  apply IsOpenImmersion.isPullback
  · simp [Category.assoc,←Category.assoc (i ∣_ O) O.ι,morphismRestrict_ι]
  · ext w
    change (e) w ∈ Set.range (A).ι ↔ w ∈ Set.range ((a) ≫ (t))
    rw [Scheme.Opens.range_ι]
    constructor
    · rintro ⟨v,hv,fac⟩
      obtain ⟨z,hz,hw⟩ := Scheme.exists_preimage_of_isPullback (interiorClosed_schematicImageSquare i j) v w fac
      exact ⟨⟨z,show i z ∈ O from hz ▸ hv⟩,hw⟩
    · rintro ⟨z,rfl⟩
      exact ⟨i ((a) z),z.property,(congrArg (fun m : Z ⟶ X ↦ m ((a) z)) (h).toImage_imageι).symm⟩

end DimensionGrowth.EndpointOrthogonality
