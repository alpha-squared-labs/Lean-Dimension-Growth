/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierGeneratorCompactification
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.FiniteModels.EllipticPencilModTwoCharacterFinite
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierRegularCharacter
public import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactRestrictionCohomologyAction
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleCoverSchemeDeck

/-! At each finite precision the additive group underlying compact
cohomology of the universal character line can be calculated on the
projective line in the generator coordinate of the actual additive cover. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Polynomial
namespace DimensionGrowth.ArtinSchreierTwist

/-- Positive affine translation on the actual site cover, with explicit
inverse given by translation by the negative field element. -/
def siteDeckIso {k A : Type} [Field k] [Fintype k] [CommRing A] [Algebra k A]
    (r : A) (et : Algebra.Etale A (Cover k r)) (a : k) : siteObject k r et ≅ siteObject k r et where
  hom := siteDeck k r et a
  inv := siteDeck k r et (-a)
  hom_inv_id := by rw [siteDeck_comp_add,add_neg_cancel,siteDeck_zero]
  inv_hom_id := by rw [siteDeck_comp_add,neg_add_cancel,siteDeck_zero]

end DimensionGrowth.ArtinSchreierTwist

namespace DimensionGrowth.FixedSquareEllipticOpen
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine
open ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] (m d e : k)
local notation "κ" => Alg k
local notation "inc" => algebraMap k κ
local instance : NeZero (2:κ) := ⟨fun h ↦ NeZero.ne (2:k) ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
local instance : NeZero (3:κ) := ⟨fun h ↦ NeZero.ne (3:k) ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
local notation "disc" => fixedSquareDiscriminant (inc m) (inc d) (inc e)
local notation "c" => parameterCompactification κ disc
local notation "C" => parameterCompactification k (fixedSquareDiscriminant m d e)
local notation "A" => FixedSquareEllipticOpen.Ring (inc m) (inc d) (inc e)
local notation "tg" => parameter (inc m) (inc d) (inc e)
local notation "etg" => parameterCover_etale_over k (inc m) (inc d) (inc e)
local notation "Z" => ArtinSchreierTwist.siteObject k tg etg
local notation "R" n:arg => ZMod (2 ^ n)
local notation "L" n:arg => levelSheaf (parameter m d e) (parameterCover_etale_over k m d e) n
local notation "Lg" n:arg => levelSheaf tg etg n
local notation "J" n:arg => arithmeticPullback (pencilLineProjection k) AddCommGrpCat.{0} ⋙ Sheaf.functorH.{0} _ n

local notation "H" n:arg i:arg => sheafCompose (c).Xbar.smallEtaleTopology
  (forget₂ (ModuleCat.{0} (R n)) AddCommGrpCat.{0}) ⋙ Sheaf.functorH.{0} _ i
local notation "LC" n:arg => (constantSheaf (Z).left.smallEtaleTopology (ModuleCat.{0} (R n))).obj
  (ModuleCat.of (R n) (R n))

/-- The arithmetic inverse image identifies the actual cohomology modules
over the full group ring of the geometric character line. -/
def characterLevel_geometricLine (n i : ℕ) :
    realizedModule (J i) ((extensionByZero (C).j (Level k n)).obj (L n)) ≃ₗ[Level k n]
      moduleCohomology ((extensionByZero (c).j (Level k n)).obj (Lg n)) i := by
  let geom := (extensionByZeroArithmeticIso (pencilProjection_isPullback m d e) (Level k n)).app (L n) ≪≫
    (extensionByZero (c).j _).mapIso (geometricCharacterLineIso m d e n)
  exact (arithmeticRealizationEquiv (pencilLineProjection k) ((extensionByZero (C).j _).obj (L n)) i).trans
    (moduleCohomologyEquiv geom i)

/-- Restricting the geometric character line to ordinary coefficients gives
the permutation sheaf of the actual Artin–Schreier cover. -/
def characterLevel_geometricPermutation (n i : ℕ) :
    realizedModule (J i) ((extensionByZero (C).j (Level k n)).obj (L n)) ≃+
      compactCohomology (c).j (coverPermutationSheaf (R n) Z) i :=
  (characterLevel_geometricLine m d e n i).toAddEquiv.trans
    (compactRestrictionCohomologyEquiv (c).j (algebraMap (R n) (Level k n)) (regularCharacterSheafIso tg etg (R n)) i)

/-- Realize the ordinary permutation sheaf as the direct image from the
cover with its specified generator coordinate. -/
def characterLevel_permutationDirectImage (n : ℕ) :
    coverPermutationSheaf (R n) Z ≅ (etaleModuleDirectImage (Z).hom (R n)).obj (LC n) := by
  have : IsFinite (Z).hom := (generatorCover_properties κ k disc
    (discriminant_ne_zero (inc m) (inc d) (inc e))).2.1
  let basis := (finiteEtale_fibre k A tg).2.some
  let split := finiteEtaleBasisSheets etg basis
  let sur := split.choose_spec.choose_spec.choose
  let sheets := split.choose_spec.choose_spec.choose_spec
  exact permutationGeometricDirectImageIso (Z) (R n) sur sheets.choose sheets.choose_spec

/-- The sectionwise inverse deck pullback on the actual open scheme direct image. -/
def characterLevel_schemeInverseDeck (n : ℕ) (a : k) :
    (etaleModuleDirectImage (Z).hom (R n)).obj (LC n) ⟶ (etaleModuleDirectImage (Z).hom (R n)).obj (LC n) :=
  let d := siteDeckIso tg etg a
  schemeConstantDeck (Z) (R n) (coverDeckSchemeIso (Z) d.symm) (MorphismProperty.Over.w d.inv)

/-- The geometric comparison intertwines the positive cover permutation
and the inverse scheme pullback on actual direct-image sections. -/
theorem characterLevel_permutationDirectImage_deck (n : ℕ) (a : k) :
    let U := Spec (CommRingCat.of A)
    let P := freeSections (R n) U ⋙ presheafToSheaf U.smallEtaleTopology (ModuleCat.{0} (R n))
    P.map (siteDeck k tg etg a) ≫ (characterLevel_permutationDirectImage m d e n).hom =
      (characterLevel_permutationDirectImage m d e n).hom ≫ characterLevel_schemeInverseDeck m d e n a := by
  have : IsFinite (Z).hom := (generatorCover_properties κ k disc
    (discriminant_ne_zero (inc m) (inc d) (inc e))).2.1
  let split := finiteEtaleBasisSheets etg (finiteEtale_fibre k A tg).2.some
  let sur := split.choose_spec.choose_spec.choose
  let sheets := split.choose_spec.choose_spec.choose_spec
  exact permutationGeometricDirectImageIso_deck (Z) (R n) sur sheets.choose sheets.choose_spec (siteDeckIso tg etg a)

/-- Compact Shapiro for the permutation sheaf on the geometric parameter line. -/
def characterLevel_permutationGeneratorCompact (n i : ℕ) :
    compactCohomology (c).j (coverPermutationSheaf (R n) Z) i ≃+
      compactCohomology (generatorCompactOpen κ k disc) (LC n) i :=
  (((H n i).mapIso ((extensionByZero (c).j (R n)).mapIso
    (characterLevel_permutationDirectImage m d e n))).addCommGroupIsoToAddEquiv).trans
    (generatorCompactShapiro κ k disc (discriminant_ne_zero (inc m) (inc d) (inc e)) _ i)

/-- The actual arithmetic inverse image and the generator compactification
compute the underlying group at every finite precision. -/
def characterLevel_generatorCompact (n i : ℕ) :
    realizedModule (J i) ((extensionByZero (C).j (Level k n)).obj (L n)) ≃+
      compactCohomology (generatorCompactOpen κ k disc) (LC n) i :=
  (characterLevel_geometricPermutation m d e n i).trans (characterLevel_permutationGeneratorCompact m d e n i)

end DimensionGrowth.FixedSquareEllipticOpen
