/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleComponentSections
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleFiniteFreeDetection
public import Mathlib.Algebra.Category.Grp.Biproducts
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts

/-! The permutation sheaf of the geometric cover is the finite biproduct
of the permutation sheaves of its components. Additivity gives the
component decomposition in every compact cohomological degree. -/
@[expose] public noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open scoped Classical
namespace DimensionGrowth.EtaleCompactSections.IntegralEtaleComponentFamily
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S : Scheme.{0}} (R : Type) [CommRing R] (V : S.Etale) (F : IntegralEtaleComponentFamily V.hom)
local notation "P" W:arg => coverPermutationSheaf R W
local notation "Sh" => Sheaf S.smallEtaleTopology (ModuleCat.{0} R)
local notation "Wi" i:arg => F.sitePiece V i

/-- The map from the free sheaf of one component is corepresented by the
restriction of the universal section. -/
def permutationInclusion (i : F.ι) : P (Wi i) ⟶ P V :=
  (coverPermutationForms (Wi i) (P V)).symm
    ((P V).obj.map (F.siteInclusion V i).op (coverPermutationForms V (P V) (𝟙 _)))

theorem permutationInclusion_comp (i : F.ι) (G : Sh) (a : P V ⟶ G) :
    coverPermutationForms (Wi i) G (F.permutationInclusion R V i ≫ a) =
      G.obj.map (F.siteInclusion V i).op (coverPermutationForms V G a) := by
  rw [coverPermutationForms_comp,permutationInclusion,Equiv.apply_symm_apply]
  have nat := a.hom.naturality_apply (F.siteInclusion V i).op (coverPermutationForms V (P V) (𝟙 _))
  have base := coverPermutationForms_comp V (𝟙 (P V)) a
  rw [Category.id_comp] at base
  exact nat.trans (congrArg _ base.symm)

/-- The component inclusions form a coproduct cocone of actual permutation
sheaves on the original étale site. -/
def permutationIsColimit : IsColimit (Cofan.mk (P V) (F.permutationInclusion R V)) := by
  let E (G : Sh) : (P V ⟶ G) ≃ (∀ i : F.ι, P (Wi i) ⟶ G) :=
    (coverPermutationForms V G).trans (((F.sectionsEquiv V G).toEquiv).trans
      (Equiv.piCongrRight (fun i ↦ (coverPermutationForms (Wi i) G).symm)))
  have ev (G : Sh) (a : P V ⟶ G) (i : F.ι) : E G a i = F.permutationInclusion R V i ≫ a := by
    apply (coverPermutationForms (Wi i) G).injective
    change coverPermutationForms _ _ ((coverPermutationForms _ _).symm _) = _
    rw [Equiv.apply_symm_apply]
    exact (F.sectionsEquiv_apply V G (coverPermutationForms V G a) i).trans (F.permutationInclusion_comp R V i G a).symm
  refine Cofan.IsColimit.mk _ (fun s ↦ (E s.pt).symm s.inj) ?_ ?_
  · intro s i
    change F.permutationInclusion R V i ≫ (E s.pt).symm s.inj = s.inj i
    rw [← ev,Equiv.apply_symm_apply]
  · intro s a ha
    apply (E s.pt).injective
    rw [Equiv.apply_symm_apply]
    funext i
    exact (ev s.pt a i).trans (ha i)

local instance : Finite F.ι := F.finite
local instance (B : Scheme.{0}) : HasFiniteBiproducts (Sheaf B.smallEtaleTopology (ModuleCat.{0} R)) :=
  HasFiniteBiproducts.of_hasFiniteProducts

/-- The geometric component decomposition in the category of étale
module sheaves. -/
def permutationBiproduct : P V ≅ ⨁ (fun i : F.ι ↦ P (Wi i)) :=
  (F.permutationIsColimit R V).coconePointUniqueUpToIso (biproduct.isColimit _)

variable {X : Scheme.{0}} (j : S ⟶ X) [IsOpenImmersion j]
local notation "E" => extensionByZero j R
local notation "O" => openSite j
local notation "H" n:arg => sheafCompose X.smallEtaleTopology (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}) ⋙ Sheaf.functorH.{0} X.smallEtaleTopology n
local instance : (E).IsLeftAdjoint := (extensionByZeroAdjunction j).isLeftAdjoint
local instance : PreservesBinaryBiproducts (E) := preservesBinaryBiproducts_of_preservesBinaryCoproducts _
local instance : (E).Additive := Functor.additive_of_preservesBinaryBiproducts _

/-- After extension by zero, the represented sheaf on the compactification
is still the biproduct of the represented sheaves of the components. -/
def ambientPermutationBiproduct : P ((O).obj V) ≅ ⨁ (fun i : F.ι ↦ P ((O).obj (Wi i))) :=
  (openPermutationExtensionIso (R := R) j V).symm ≪≫ (E).mapIso (F.permutationBiproduct R V) ≪≫
    (E).mapBiproduct _ ≪≫ biproduct.mapIso (fun i ↦ openPermutationExtensionIso (R := R) j (Wi i))

/-- In all degrees, compact cohomology of the permutation sheaf is the
ordinary product of compact cohomology of its component permutation sheaves. -/
def compactPermutationComponents (n : ℕ) :
    moduleCohomology ((E).obj (P V)) n ≃+ ∀ i : F.ι, moduleCohomology ((E).obj (P (Wi i))) n := by
  let Hc := E ⋙ H n
  exact (Hc.mapIso (F.permutationBiproduct R V) ≪≫ Hc.mapBiproduct _ ≪≫ AddCommGrpCat.biproductIsoPi _).addCommGroupIsoToAddEquiv

/-- The canonical coordinates for an additive functor on a finite
biproduct read the images of the original projections. -/
theorem detected_of_finiteBiproduct {A : Type*} [Category* A] [Preadditive A] [HasFiniteBiproducts A]
    {I : Type} [Finite I] (Dfun : A ⥤ AddCommGrpCat.{0}) [Dfun.Additive] (W : I → A) {Z T : A}
    (iso : Z ≅ ⨁ W) (detect : ∀ i, ∀ x : Dfun.obj (W i), (∀ a : W i ⟶ T, Dfun.map a x = 0) → x = 0)
    (x : Dfun.obj Z) (zero : ∀ a : Z ⟶ T, Dfun.map a x = 0) : x = 0 := by
  let u := Dfun.mapBiproduct W
  let v := AddCommGrpCat.biproductIsoPi (Dfun.obj ∘ W)
  let eq := Dfun.mapIso iso ≪≫ u ≪≫ v
  apply eq.addCommGroupIsoToAddEquiv.injective
  rw [map_zero]
  funext i
  let read := iso.hom ≫ biproduct.π W i
  have val : Dfun.map read x = 0 := by
    apply detect i
    intro a
    rw [← Functor.map_comp_apply]
    exact zero _
  have proj : v.hom ≫ AddCommGrpCat.ofHom (Pi.evalAddMonoidHom (fun j ↦ Dfun.obj (W j)) i) =
      biproduct.π (Dfun.obj ∘ W) i := by
    rw [← AddCommGrpCat.biproductIsoPi_inv_comp_π]
    exact v.hom_inv_id_assoc _
  have read_eq : eq.hom ≫ AddCommGrpCat.ofHom (Pi.evalAddMonoidHom (fun j ↦ Dfun.obj (W j)) i) = Dfun.map read := by
    change (Dfun.map iso.hom ≫ u.hom ≫ v.hom) ≫ _ = _
    rw [Category.assoc,Category.assoc,proj]
    exact (congrArg (Dfun.map iso.hom ≫ ·) (Dfun.biproductComparison_π W i)).trans (Dfun.map_comp _ _).symm
  exact (congrArg (fun a : Dfun.obj Z ⟶ Dfun.obj (W i) ↦ a x) read_eq).trans val

/-- Joint detection on the ambient compactification follows from detection
on each component permutation sheaf. -/
theorem ambientPermutationDetected_of_components
    (detect : ∀ i : F.ι, ambientPermutationDetected j R (Wi i)) : ambientPermutationDetected j R V := by
  intro x van
  exact detected_of_finiteBiproduct (H 2) (fun i : F.ι ↦ P ((O).obj (Wi i)))
    (F.ambientPermutationBiproduct R V j) detect x van

/-- The augmentation on a represented cover is the functional whose
section is the constant scalar one on the entire covering object. -/
def permutationAugmentation {B : Scheme.{0}} (W : B.Etale) :
    coverPermutationSheaf R W ⟶ (constantSheaf B.smallEtaleTopology (ModuleCat.{0} R)).obj (ModuleCat.of R R) :=
  (coverPermutationForms W _).symm
    (((toSheafify B.smallEtaleTopology ((Functor.const _).obj (ModuleCat.of R R))).app (op W)) (1 : R))

/-- It suffices that the single scalar augmentation detect degree two on
each individual component. -/
theorem ambientPermutationDetected_of_componentAugmentations
    (aug : ∀ i : F.ι, Function.Injective ((H 2).map (permutationAugmentation R ((O).obj (Wi i))))) :
    ambientPermutationDetected j R V := by
  apply F.ambientPermutationDetected_of_components R V j
  intro i x zero
  apply aug i
  exact (zero _).trans (map_zero _).symm

end DimensionGrowth.EtaleCompactSections.IntegralEtaleComponentFamily

namespace DimensionGrowth.FixedSquareEllipticOpen
open EtaleCompactSections ArtinSchreierTwist.FiniteCoefficients EllipticArtinSchreier
set_option quotPrecheck false
variable {k : Type} [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)] (m d e : k)
local notation "κ" => Alg k
local notation "inc" => algebraMap k κ
local instance : NeZero (2:κ) := ⟨fun h ↦ NeZero.ne (2:k) ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
local instance : NeZero (3:κ) := ⟨fun h ↦ NeZero.ne (3:k) ((inc).injective (by simpa only [map_ofNat,map_zero] using h))⟩
local notation "C" => parameterCompactification κ (fixedSquareDiscriminant (inc m) (inc d) (inc e))
local notation "Y" => modTwoProductCover (inc m) (inc d) (inc e) k
local notation "F" => modTwoProductCurveComponents m d e

/-- Scalar evaluations on the individual geometric components suffice
for arithmetic compact cohomology to vanish in degree two. -/
theorem arithmeticCompactSecond_of_scalarComponents (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k] (large : 3 < p) (nt : ψ ≠ 1)
    (detect : ∀ i : (F).ι, ambientPermutationDetected (C).j (ZMod 2) ((F).sitePiece Y i)) :
    IsZero (arithmeticCompactGroup m d e ι ψ 2) :=
  arithmeticCompactSecond_of_scalarPermutation m d e ι ψ large nt
    ((F).ambientPermutationDetected_of_components (ZMod 2) Y (C).j detect)

/-- For the arithmetic pencil one explicit ordinary scalar functional
per geometric component suffices. -/
theorem arithmeticCompactSecond_of_scalarAugmentations (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k] (large : 3 < p) (nt : ψ ≠ 1)
    (aug : ∀ i : (F).ι, Function.Injective ((sheafCompose (C).Xbar.smallEtaleTopology
      (forget₂ (ModuleCat.{0} (ZMod 2)) AddCommGrpCat.{0}) ⋙ Sheaf.functorH.{0} (C).Xbar.smallEtaleTopology 2).map
        (IntegralEtaleComponentFamily.permutationAugmentation (ZMod 2) ((openSite (C).j).obj ((F).sitePiece Y i))))) :
    IsZero (arithmeticCompactGroup m d e ι ψ 2) :=
  arithmeticCompactSecond_of_scalarPermutation m d e ι ψ large nt
    ((F).ambientPermutationDetected_of_componentAugmentations (ZMod 2) Y (C).j aug)

end DimensionGrowth.FixedSquareEllipticOpen
