/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.FiniteModels.EllipticPencilModTwoIncidenceSum
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilTranslatedTrace

/-! Compact cohomology of the three-sheet incidence sum, for the actual
arithmetic inverse image and the same translated geometric Frobenius as
the first-level group-ring trace. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped Classical
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace DimensionGrowth.EtaleCompactSections

variable {Y : Scheme.{0}} (R : Type) [CommRing R]
local notation "Sh" => Sheaf Y.smallEtaleTopology (ModuleCat.{0} R)
local notation "Ab" => AddCommGrpCat.{0}
variable (T : Sheaf Y.smallEtaleTopology Ab ⥤ Ab) [T.Additive]
local notation "Forget" => sheafCompose Y.smallEtaleTopology (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0})

def realizedLinearFunctor : Sh ⥤ ModuleCat.{0} R where
  obj F := realizedModule T F
  map {X Y} f := ModuleCat.ofHom (X := realizedModule T X) (Y := realizedModule T Y) (realizedLinearMap T f)
  map_id X := by
    ext x
    exact ConcreteCategory.congr_hom (((Forget) ⋙ T).map_id X) x
  map_comp f g := by
    ext x
    exact ConcreteCategory.congr_hom (((Forget) ⋙ T).map_comp f g) x

instance : (realizedLinearFunctor R T).Additive where
  map_add {X Y} {f g} := by
    ext x
    exact ConcreteCategory.congr_hom (((Forget) ⋙ T).map_add (f:=f) (g:=g)) x

def realizedLinearAction (a : T ⟶ T) : realizedLinearFunctor R T ⟶ realizedLinearFunctor R T where
  app X := ModuleCat.ofHom (X:=realizedModule T X) (Y:=realizedModule T X) (realizedModuleAction T a X)
  naturality {X Y} f := by
    ext x
    exact ConcreteCategory.congr_hom (a.naturality ((Forget).map f)) x

/-- Every natural action is block diagonal on the realized splitting.
Both coordinates carry the action induced by the same transformation. -/
theorem realizedBiprod_action {C : Type*} [Category* C] [Preadditive C]
    {M X Z : C} [HasBinaryBiproduct X Z] (F : C ⥤ ModuleCat.{0} R)
    [F.PreservesZeroMorphisms] [PreservesBinaryBiproduct X Z F]
    (N : F ⟶ F) (s : M ≅ X ⊞ Z) :
    let e := F.mapIso s ≪≫ F.mapBiprod X Z
    N.app M ≫ e.hom=e.hom ≫ biprod.map (N.app X) (N.app Z) := by
  intro e
  apply biprod.hom_ext
  · simp only [e,Iso.trans_hom,Functor.mapIso_hom,Category.assoc,Functor.mapBiprod_hom,
      biprod.lift_fst,biprod.map_fst,biprod.lift_fst_assoc,←Functor.map_comp_assoc,←Functor.map_comp]
    exact (N.naturality (s.hom ≫ biprod.fst)).symm
  · simp only [e,Iso.trans_hom,Functor.mapIso_hom,Category.assoc,Functor.mapBiprod_hom,
      biprod.lift_snd,biprod.map_snd,biprod.lift_snd_assoc,←Functor.map_comp_assoc,←Functor.map_comp]
    exact (N.naturality (s.hom ≫ biprod.snd)).symm

end DimensionGrowth.EtaleCompactSections

namespace DimensionGrowth.FixedSquareEllipticOpen
open EtaleCompactSections EtaleLinearHom ArtinSchreierTwist ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] (m d e : k)
local notation "Λ" => Level k 1
local notation "U" => Spec (CommRingCat.of (Ring m d e))
local notation "C" => parameterCompactification k (fixedSquareDiscriminant m d e)
local notation "V" => primitiveTwoCover m d e
local notation "Z" => ArtinSchreierTwist.siteObject k (parameter m d e) (parameterCover_etale_over k m d e)
local notation "P" Y:arg => coverPermutationSheaf Λ Y
local notation "E" => Sheaf.composeAndSheafify (U).smallEtaleTopology
  (ModuleCat.extendScalars.{0,0,0} (algebraMap (ZMod 2) Λ))
local notation "T" => (E).obj (torsionModuleSheaf m d e 1)
local notation "L" => levelSheaf (parameter m d e) (parameterCover_etale_over k m d e) 1
local notation "D" => torsionTwistedDual m d e 1 k
local notation "A" => (E).obj (coverPermutationSheaf (ZMod 2) V)
local notation "H" j:arg => arithmeticPullback (pencilLineProjection k) AddCommGrpCat.{0} ⋙ Sheaf.functorH.{0} _ j

abbrev modTwoArithmeticCompact (j : ℕ) :=
  extensionByZero (C).j Λ ⋙ realizedLinearFunctor Λ (H j)

instance modTwoArithmeticCompact_additive (j : ℕ) : (modTwoArithmeticCompact m d e j).Additive := by
  let : (extensionByZero (C).j Λ).IsLeftAdjoint := (extensionByZeroAdjunction (C).j).isLeftAdjoint
  let : PreservesBinaryBiproducts (extensionByZero (C).j Λ) := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  let : (extensionByZero (C).j Λ).Additive := Functor.additive_of_preservesBinaryBiproducts _
  dsimp only [modTwoArithmeticCompact]
  infer_instance

/-- Inverse translation by a on the universal coefficient module, followed
by geometric Frobenius on the arithmetic compactification. -/
def modTwoTranslatedCompact (j : ℕ) (a : k) :
    modTwoArithmeticCompact m d e j ⟶ modTwoArithmeticCompact m d e j :=
  universal k (ZMod 2) (-a) • Functor.whiskerLeft (extensionByZero (C).j Λ)
    (realizedLinearAction Λ (H j) (deckCohomology (pencilLineProjection k)
      (pencilLineConstantIso (geometricConstantFrobenius k))
      (pencilLineConstantIso_projection (geometricConstantFrobenius k)) j))

/-- At degree one on the twisted-dual summand, this is the existing
translated Frobenius of the finite-precision trace criterion. -/
theorem modTwoTranslatedCompact_degreeOne (a : k) (x : arithmeticFirstLevelModule m d e 1) :
    (modTwoTranslatedCompact m d e 1 a).app D x=arithmeticFirstTranslatedAction m d e 1 a x := rfl

local notation "G" j:arg => modTwoArithmeticCompact m d e j
local notation "N" j:arg a:arg => modTwoTranslatedCompact m d e j a

/-- The actual compact groups of the character part split equivariantly
in each degree, including precision one in the original arithmetic tower. -/
def modTwoCharacterCompactIso (j : ℕ) :
    (G j).obj (linearHomSheaf A L) ≅ (G j).obj (L) ⊞ (G j).obj (D) := by
  let : (G j).Additive := modTwoArithmeticCompact_additive m d e j
  let : PreservesBinaryBiproduct L D (G j) := preservesBinaryBiproduct_of_preservesBinaryCoproduct (G j)
  exact (G j).mapIso (modTwoProductCharacterSum m d e k) ≪≫ (G j).mapBiprod _ _

theorem modTwoCharacterCompact_translated (j : ℕ) (a : k) :
    (N j a).app (linearHomSheaf A L) ≫ (modTwoCharacterCompactIso m d e j).hom =
      (modTwoCharacterCompactIso m d e j).hom ≫ biprod.map ((N j a).app L) ((N j a).app D) := by
  let : (G j).Additive := modTwoArithmeticCompact_additive m d e j
  let : PreservesBinaryBiproduct L D (G j) := preservesBinaryBiproduct_of_preservesBinaryCoproduct (G j)
  exact realizedBiprod_action Λ (G j) (N j a) (modTwoProductCharacterSum m d e k)

/-- The same constant-field Frobenius acts on the finite product cover
and the two summands from the three-sheet incidence. -/
def modTwoPermutationCompactIso (j : ℕ) :
    (G j).obj (P (modTwoProductCover m d e k)) ≅ (G j).obj (P Z) ⊞ (G j).obj (linearHomSheaf T (P Z)) := by
  let : (G j).Additive := modTwoArithmeticCompact_additive m d e j
  let : PreservesBinaryBiproduct (P Z) (linearHomSheaf T (P Z)) (G j) :=
    preservesBinaryBiproduct_of_preservesBinaryCoproduct (G j)
  exact (G j).mapIso (modTwoProductPermutationSum m d e k) ≪≫ (G j).mapBiprod _ _

theorem modTwoPermutationCompact_translated (j : ℕ) (a : k) :
    (N j a).app (P (modTwoProductCover m d e k)) ≫ (modTwoPermutationCompactIso m d e j).hom =
      (modTwoPermutationCompactIso m d e j).hom ≫ biprod.map ((N j a).app (P Z)) ((N j a).app (linearHomSheaf T (P Z))) := by
  let : (G j).Additive := modTwoArithmeticCompact_additive m d e j
  let : PreservesBinaryBiproduct (P Z) (linearHomSheaf T (P Z)) (G j) :=
    preservesBinaryBiproduct_of_preservesBinaryCoproduct (G j)
  exact realizedBiprod_action Λ (G j) (N j a) (modTwoProductPermutationSum m d e k)

end DimensionGrowth.FixedSquareEllipticOpen
