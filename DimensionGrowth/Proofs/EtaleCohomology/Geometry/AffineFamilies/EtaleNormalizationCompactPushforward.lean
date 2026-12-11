/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BaseChange.EtaleProperExtensionByZero
public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Coverings.EtaleCurveCoverCompletion

/-! Extension by zero commutes with the direct image along the actual
relative normalization of the projective parameter curve in its finite
cover, including its possibly ramified boundary. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V U C : Scheme.{0}} (h : V ⟶ U) [IsFinite h]
  (j : U ⟶ C) [IsOpenImmersion j] [QuasiCompact j] {R : Type} [CommRing R]
local notation "M" => ModuleCat.{0} R

attribute [local instance] finiteCoverNormalization_open

/-- For every coefficient sheaf on the actual open cover, the direct
image of its extension by zero along the normalization map is the
extension by zero of its direct image on the parameter open. -/
def normalizationCoverExtensionByZero (F : Sheaf V.smallEtaleTopology M) :
    (extensionByZero j R).obj ((etaleModuleDirectImage h R).obj F) ≅
      (etaleModuleDirectImage (h ≫ j).fromNormalization R).obj ((extensionByZero (h ≫ j).toNormalization R).obj F) :=
  properDirectImageExtensionByZeroIso (finiteCoverNormalization_isPullback h j).flip F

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
attribute [local instance] finiteCoverNormalization_open

/-- The sheaf comparison on the nonzero two-torsion times Artin–Schreier
cover and its actual normalization over the geometric parameter line. -/
def modTwoProductNormalizationExtensionByZero
    (F : Sheaf (Y).left.smallEtaleTopology (ModuleCat.{0} (ZMod 2))) :
    (extensionByZero (C).j (ZMod 2)).obj ((etaleModuleDirectImage (Y).hom (ZMod 2)).obj F) ≅
      (etaleModuleDirectImage ((Y).hom ≫ (C).j).fromNormalization (ZMod 2)).obj
        ((extensionByZero ((Y).hom ≫ (C).j).toNormalization (ZMod 2)).obj F) :=
  normalizationCoverExtensionByZero (Y).hom (C).j F

end DimensionGrowth.FixedSquareEllipticOpen
