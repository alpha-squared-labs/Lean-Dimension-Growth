/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityUnitChartCompactLine
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilCompactification

/-! The explicit projective compactification of the standard polynomial line
and its normalized Artin–Schreier character, obtained from the parameter open D=1. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections ArtinSchreierTwist
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (K : Type) [CommRing K]
local notation "A" => Localization.Away (1 : K[X])
local notation "e" => (IsLocalization.atOne K[X] A).symm
local notation "φ" => (e).toRingHom
local notation "a" => CommRingCat.ofHom (φ)
local notation "s" => Spec.map (a)
local notation "C" => parameterCompactification K (1 : K[X])
local notation "π" => standardCompactLineProjection K

theorem standardLine_one_coordinates_isIso : IsIso (s) := by
  have : IsIso (a) := (ConcreteCategory.isIso_iff_bijective _).mpr (e).bijective
  exact inferInstanceAs (IsIso (Spec.map (a)))
attribute [local instance] standardLine_one_coordinates_isIso

theorem standardLine_one_coordinates_over : (s) ≫ parameterStructure (1 : K[X]) = (π) := by
  have left : (s) ≫ parameterInclusion (1 : K[X]) = 𝟙 _ := by
    rw [parameterInclusion, ← Spec.map_comp, ← Spec.map_id]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro P
    exact (e).commutes P
  simp only [parameterStructure, ← Category.assoc, left, Category.id_comp]

/-- The proper model is the given projective line with its entire affine chart
identified with Spec K[X] by localization at one. -/
def standardLineProjectiveCompactification : TauCeti.Compactification (π) :=
  (C).precomp (s) (standardLine_one_coordinates_over K)

variable {k Λ : Type} [Field k] [Fintype k] [CommRing Λ] [Nontrivial K] [Algebra k K]
  (ψ : AddChar k Λ)
local instance : Nontrivial A := (e).toEquiv.nontrivial
local notation "t" => algebraMap K[X] A X
local notation "F" => characterSheaf (t) (finiteEtale_fibre k A (t)).1 ψ
local notation "L" => characterSheaf (X : K[X]) (finiteEtale_fibre k K[X] X).1 ψ
local notation "T" => standardLineProjectiveCompactification K

/-- The two extensions by zero of the normalized character are isomorphic
on the identical projective scheme. -/
def standardLine_one_compactCharacter :
    (extensionByZero (C).j Λ).obj (F) ≅ (extensionByZero (T).j Λ).obj (L) := by
  let change := characterPullback ψ (φ) (fun x ↦ (e).commutes (algebraMap k K[X] x))
    (t) (X : K[X]) ((e).commutes X)
  exact compactInteriorIso (C) (s) (standardLine_one_coordinates_over K) Λ (F) ≪≫
    (extensionByZero (T).j Λ).mapIso change

/-- Change of interior coordinates on the proper line transports the actual
compact cohomology, in each degree and over the original coefficient ring. -/
def standardLine_one_compactCohomology (d : ℕ) :
    compactCohomology (C).j (F) d ≃+ compactCohomology (T).j (L) d :=
  ((sheafCompose (C).Xbar.smallEtaleTopology (forget₂ (ModuleCat.{0} Λ) AddCommGrpCat.{0}) ⋙
    Sheaf.functorH.{0} _ d).mapIso (standardLine_one_compactCharacter K ψ)).addCommGroupIsoToAddEquiv

end DimensionGrowth.EndpointOrthogonality
