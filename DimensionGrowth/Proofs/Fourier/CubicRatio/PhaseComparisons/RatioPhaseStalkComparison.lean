/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioAffineArtinSchreierCharacter
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierEtaleFrobenius

/-! Actual geometric stalk action of the small étale Artin–Schreier factor
for the affine phase used in the ratio twist. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CommAlgCat
namespace DimensionGrowth.ArtinSchreierTwist
variable {k A E Ω Λ : Type} [Field k] [Fintype k] [CommRing A] [Nontrivial A]
  [Field E] [Field Ω] [IsSepClosed Ω] [CommRing Λ] [Algebra k A] [Algebra A E]
  [Algebra k E] [IsScalarTower k A E] [Algebra E Ω] [Algebra A Ω] [Algebra k Ω]
  [IsScalarTower k A Ω] [IsScalarTower A E Ω] [IsScalarTower k E Ω]
  (r : A) (ψ : AddChar k Λ)

set_option quotPrecheck false
local notation "et" => (finiteEtale_fibre k A r).1
local notation "f" => algebraMap A E
local notation "Φ" => AffineEtaleStalk.geometricPoint (Ω := Ω) (f)

/-- For arbitrary commutative coefficients the scalar in the affine ratio
representation acts on the genuine character-sheaf stalk of the same phase. -/
theorem ratioPhaseCharacter_stalkAction (o : Cover k r →ₐ[A] Ω) (g : Ω ≃ₐ[E] Ω)
    (v : ((Φ).sheafFiber (A := ModuleCat Λ)).obj (characterSheaf r (et) ψ)) :
    (AffineEtaleStalk.pointMap (f) g).sheafFiber.app (characterSheaf r (et) ψ) v =
      (affinePhaseCharacter k Ω r o ψ (finiteEtale_fiberPostcomp A Ω (g.restrictScalars A)) : Λ) • v := by
  rw [affinePhaseCharacter_postcomp k Ω r o ψ g]
  let t : Fibre k (((algebraMap E Ω).comp (f)) r) :=
    ⟨(affinePhaseRoot k Ω r o).val, by
      rw [RingHom.comp_apply, ←IsScalarTower.algebraMap_apply]
      exact (affinePhaseRoot k Ω r o).property⟩
  exact characterSheaf_galois_smul r (et) ψ (f)
    (fun a ↦ (IsScalarTower.algebraMap_apply k A E a).symm) t g v

end DimensionGrowth.ArtinSchreierTwist
