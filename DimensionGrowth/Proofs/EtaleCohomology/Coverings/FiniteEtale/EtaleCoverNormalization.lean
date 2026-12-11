/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilAmbientDetection

/-! The normalization of the parameter compactification in the finite
cover restricts to the original cover on the discriminant open. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Limits
namespace DimensionGrowth.EtaleCompactSections

variable {V U C : Scheme.{0}} (h : V ⟶ U) [IsFinite h]
  (j : U ⟶ C) [IsOpenImmersion j] [QuasiCompact j]

/-- With its actual map to the original finite cover, the inverse image of
the parameter open in the relative normalization is a cartesian square. -/
theorem finiteCoverNormalization_isPullback :
    IsPullback (h ≫ j).toNormalization h (h ≫ j).fromNormalization j := by
  let f := h ≫ j
  let a := pullback.fst f j
  let b := pullback.snd f j
  have : IsIso a := inferInstanceAs (IsIso (pullback.fst (h ≫ j) j))
  have fac : a ≫ h = b := (cancel_mono j).mp (by simpa [a,b,f] using pullback.condition (f := h ≫ j) (g := j))
  have : IsIntegralHom b := fac ▸ (inferInstanceAs (IsIntegralHom (a ≫ h)))
  let e := (asIso a).symm ≪≫ asIso b.toNormalization ≪≫ asIso (f.normalizationPullback j)
  apply IsPullback.of_iso_pullback ⟨f.toNormalization_fromNormalization⟩ e
  · change (inv a ≫ b.toNormalization ≫ f.normalizationPullback j) ≫ _ = _
    rw [Category.assoc,Category.assoc]
    exact (congrArg (inv a ≫ ·) (f.toNormalization_normalizationPullback_fst j)).trans (IsIso.inv_hom_id_assoc a _)
  · change (inv a ≫ b.toNormalization ≫ f.normalizationPullback j) ≫ _ = _
    rw [Category.assoc,Category.assoc,Scheme.Hom.normalizationPullback_snd,Scheme.Hom.toNormalization_fromNormalization,← fac,IsIso.inv_hom_id_assoc]

/-- The missing points upstairs are exactly the inverse image of the
missing points on the parameter curve. -/
theorem finiteCoverNormalization_boundary (z : (h ≫ j).normalization) :
    z ∉ Set.range (h ≫ j).toNormalization ↔ (h ≫ j).fromNormalization z ∉ Set.range j := by
  apply not_congr
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨h v,congrArg (fun g : V ⟶ C ↦ g v) (h ≫ j).toNormalization_fromNormalization.symm⟩
  · rintro ⟨u,hu⟩
    obtain ⟨v,hv,_⟩ := Scheme.exists_preimage_of_isPullback (finiteCoverNormalization_isPullback h j) z u hu.symm
    exact ⟨v,hv⟩

end DimensionGrowth.EtaleCompactSections

namespace DimensionGrowth.FixedSquareEllipticOpen
open EtaleCompactSections ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] (m d e : k)
local notation "κ" => Alg k
local notation "inc" => algebraMap k κ
local instance : NeZero (2:κ) := ⟨fun h ↦ NeZero.ne (2:k) ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
local instance : NeZero (3:κ) := ⟨fun h ↦ NeZero.ne (3:k) ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
local notation "C" => parameterCompactification κ (fixedSquareDiscriminant (inc m) (inc d) (inc e))
local notation "Y" => modTwoProductCover (inc m) (inc d) (inc e) k

/-- The finite nonzero two-torsion times Artin–Schreier cover is the full
open fibre of the normalization of the projective parameter line in it. -/
theorem modTwoProductNormalization_isPullback :
    IsPullback ((Y).hom ≫ (C).j).toNormalization (Y).hom ((Y).hom ≫ (C).j).fromNormalization (C).j :=
  finiteCoverNormalization_isPullback (Y).hom (C).j

end DimensionGrowth.FixedSquareEllipticOpen
