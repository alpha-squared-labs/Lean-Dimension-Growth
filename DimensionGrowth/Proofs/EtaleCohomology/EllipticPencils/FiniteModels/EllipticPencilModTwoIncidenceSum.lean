/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.FiniteModels.EllipticPencilModTwoProductCover
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.FiniteModels.EllipticPencilIntegralSecond
import all DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.FiniteModels.EllipticPencilModTwoCoverReduction
import all DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleLinearHomFrame

/-! The full three-sheet incidence splitting, after dualizing into the
actual Artin–Schreier line on the arithmetic parameter open. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Classical
set_option quotPrecheck false
namespace DimensionGrowth.EtaleLinearHom

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S : Scheme.{0}} {R : Type} [CommRing R]
local notation "Sh" => ModSheaf S R

/-- Precomposition in the source of the sheaf of local linear homomorphisms. -/
def linearHomInSource (G : Sh) : Shᵒᵖ ⥤ Sh where
  obj X := linearHomSheaf X.unop G
  map f := linearHomArrow f.unop (𝟙 G)
  map_id X := by
    apply Sheaf.hom_ext
    ext U x
    apply (sectionsEquiv X.unop G U.unop).injective
    rw [linearHomArrow_apply]
    simp
  map_comp f g := by
    apply Sheaf.hom_ext
    ext U x
    apply (sectionsEquiv _ G U.unop).injective
    erw [linearHomArrow_apply,linearHomArrow_apply,linearHomArrow_apply]
    simp [Category.assoc]

instance (G : Sh) : (linearHomInSource G).Additive where
  map_add {X Y} {f g} := by
    apply Sheaf.hom_ext
    ext U x
    apply (sectionsEquiv _ G U.unop).injective
    change (sectionsEquiv _ G U.unop) ((linearHomArrow _ (𝟙 G)).hom.app U x) =
      (sectionsEquiv _ G U.unop) ((linearHomArrow f.unop (𝟙 G)).hom.app U x+
        (linearHomArrow g.unop (𝟙 G)).hom.app U x)
    rw [map_add,linearHomArrow_apply,linearHomArrow_apply,linearHomArrow_apply]
    simp [Preadditive.add_comp]

def linearHomSourceBiprod (X Y G : Sh) :
    linearHomSheaf (X ⊞ Y) G ≅ linearHomSheaf X G ⊞ linearHomSheaf Y G := by
  letI : PreservesBinaryBiproduct (op X) (op Y) (linearHomInSource G) :=
    preservesBinaryBiproduct_of_preservesBinaryCoproduct _
  exact (linearHomInSource G).mapIso (biprod.opIso X Y) ≪≫ (linearHomInSource G).mapBiprod (op X) (op Y)

end DimensionGrowth.EtaleLinearHom

namespace DimensionGrowth.FixedSquareEllipticOpen
open EtaleLinearHom EtaleCompactSections ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K] [NeZero (2:K)] [NeZero (3:K)]
  (m d e : K) (k : Type) [Field k] [Fintype k] [Algebra k K]
local notation "S" => Spec (CommRingCat.of (Ring m d e))
local notation "Λ" => Level k 1
local notation "V" => primitiveTwoCover m d e
local notation "Z" => ArtinSchreierTwist.siteObject k (parameter m d e) (parameterCover_etale_over k m d e)
local notation "E" => Sheaf.composeAndSheafify (S).smallEtaleTopology
  (ModuleCat.extendScalars.{0,0,0} (algebraMap (ZMod 2) Λ))
local notation "T" => (E).obj (torsionModuleSheaf m d e 1)
local notation "L" => levelSheaf (parameter m d e) (parameterCover_etale_over k m d e) 1
local notation "A" => (E).obj (coverPermutationSheaf (ZMod 2) V)

/-- The trivial line in the three-sheet incidence module contributes exactly
the coefficient sheaf itself after taking internal Hom. -/
def modTwoCoverSourceHomSum (G : ModSheaf S Λ) :
    linearHomSheaf A G ≅ G ⊞ linearHomSheaf T G :=
  linearHomSheafCongr (modTwoExtendedIncidence m d e k) (Iso.refl G) ≪≫
    linearHomSourceBiprod _ _ G ≪≫ biprod.mapIso (regularSourceHomIso G) (Iso.refl _)

/-- The permutation sheaf of the product of the actual étale covers splits,
over the arithmetic base, into the additive cover and the torsion dual
with additive permutation coefficients. -/
def modTwoProductPermutationSum :
    coverPermutationSheaf Λ (modTwoProductCover m d e k) ≅
      coverPermutationSheaf Λ Z ⊞ linearHomSheaf T (coverPermutationSheaf Λ Z) :=
  (modTwoProductCoverIso m d e k).symm ≪≫ modTwoCoverSourceHomSum m d e k _

/-- At the character summand of the actual additive cover the two summands
are the character line and the twisted dual occurring in the pencil. -/
def modTwoProductCharacterSum :
    linearHomSheaf A L ≅ L ⊞ torsionTwistedDual m d e 1 k :=
  modTwoCoverSourceHomSum m d e k _

/-- This entire direct sum is split inside the product-cover sheaf by
the universal additive-character projector, already on the arithmetic site. -/
def modTwoCharacterSumRetract (odd : ringChar k≠2) :
    Retract (L ⊞ torsionTwistedDual m d e 1 k) (coverPermutationSheaf Λ (modTwoProductCover m d e k)) := by
  let a := modTwoProductCharacterSum m d e k
  let b := modTwoProductCoverIso m d e k
  let r := linearHomRetract (Retract.refl (A)) (modTwoCharacterRetract
    (parameter m d e) (parameterCover_etale_over k m d e) (universal k (ZMod 2)) odd)
  exact (show Retract _ _ from ⟨a.inv,a.hom,a.inv_hom_id⟩).trans
    (r.trans ⟨b.hom,b.inv,b.hom_inv_id⟩)

end DimensionGrowth.FixedSquareEllipticOpen
