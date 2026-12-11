/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierGeneratorDeckCohomology
public import DimensionGrowth.Proofs.EtaleCohomology.BaseChange.EtaleProperExtensionDeck

/-! The Shapiro isomorphism of the generator compactification intertwines
ordinary cohomological deck pullback and its transport to the compact parameter
line. For an operator on the open direct image, it suffices to compare the
coefficient morphisms across the extension-by-zero isomorphism. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
namespace DimensionGrowth.EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "Ab" => AddCommGrpCat.{0}

private theorem iso_hom_eq_of_binary_embedding {A B : Ab} (m : B ⟶ AddCommGrpCat.of (ZMod 2)) [Mono m]
    (e e' : A ≅ B) : e.hom = e'.hom := by
  have inj := (AddCommGrpCat.mono_iff_injective m).mp inferInstance
  apply AddCommGrpCat.ext
  intro x
  apply inj
  have van (u : A ≅ B) : m (u.hom x) = 0 ↔ x = 0 := by
    rw [← u.addCommGroupIsoToAddEquiv.map_eq_zero_iff (x := x)]
    exact ⟨fun h ↦ inj (h.trans (map_zero m.hom).symm), fun h ↦ (congrArg m h).trans (map_zero m.hom)⟩
  exact (show ∀ p q : ZMod 2, (p = 0 ↔ q = 0) → p = q by decide) _ _ ((van e).trans (van e').symm)

/-- A subsheaf of the constant binary sheaf admits at most one isomorphism
from a fixed sheaf. On each geometric stalk the target embeds in the group of order two. -/
theorem iso_hom_eq_of_mono_binaryConstant {X : Scheme.{0}} {E F : Sheaf X.smallEtaleTopology Ab}
    (m : F ⟶ constantModTwoAbelian X) [Mono m] (e e' : E ≅ F) : e.hom = e'.hom := by
  apply ((Scheme.isConservativeFamilyOfPoints_pointSmallEtale' X).jointlyFaithful Ab).map_injective
  rintro ⟨_,⟨x⟩⟩
  let P := Scheme.pointSmallEtale (geometricPoint x)
  let r := P.sheafFiber.map m ≫ (P.sheafFiberConstantSheafIso (AddCommGrpCat.of (ZMod 2))).hom
  have : Mono r := by dsimp [r]; infer_instance
  exact iso_hom_eq_of_binary_embedding r (P.sheafFiber.mapIso e) (P.sheafFiber.mapIso e')

/-- Any coefficient isomorphism for deck pullback of the binary extension by
zero is the first arrow of the localization isomorphism used on compact cohomology. -/
theorem compactBinaryDeckIso_hom {U X : Scheme.{0}} (i : U ⟶ X) [IsOpenImmersion i]
    (b : X ≅ X) (pres : ∀ x, x ∈ Set.range i ↔ b.hom x ∈ Set.range i)
    (v : (isoRestriction b Ab).obj (compactAbelianSheaf i (constantModTwoModule U)) ≅
      compactAbelianSheaf i (constantModTwoModule U)) :
    v.hom = (compactConstantLocalizationAutomorphism i b pres).hom.τ₁ := by
  let M := ModuleCat.of (ZMod 2) (ZMod 2)
  have := compactConstantInclusion_mono i M
  exact iso_hom_eq_of_mono_binaryConstant (compactConstantInclusion i M) v
    (ShortComplex.π₁.mapIso (compactConstantLocalizationAutomorphism i b pres))

end DimensionGrowth.EtaleCompactSections

namespace DimensionGrowth.EtaleCompactSections.ParameterProjectiveLine
open ArtinSchreierTwist
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K k : Type) [Field K] [IsAlgClosed K] [Field k] [Fintype k] [Algebra k K] [NeZero (2:K)]
variable (D : K[X]) (nz : D ≠ 0)
local notation "t" => algebraMap K[X] (Localization.Away D) X
local notation "V" => Spec (.of (Cover k t))
local notation "u" => Spec.map (CommRingCat.ofHom (AdjoinRoot.of (equation k t)))
local notation "c" => parameterCompactification K D
local notation "w" => u ≫ (c).j
local notation "j" => generatorCompactOpen K k D
local notation "g" => generatorProjection K k D nz
local notation "Ab" => AddCommGrpCat.{0}
local notation "pf" => (etaleBaseChange g).sheafPushforwardContinuous Ab (c).Xbar.smallEtaleTopology
  (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K)).smallEtaleTopology

theorem generatorProjection_finite : IsFinite g := by
  obtain ⟨_, fin, _⟩ := generatorCover_properties K k D nz
  have : IsFinite (w).fromNormalization := parameterCover_normalization_finite K D (u)
  unfold generatorProjection
  infer_instance

theorem generatorProjection_coverLift : HasEtaleCoverLiftNeighborhoods g := by
  obtain ⟨intV, fin, _⟩ := generatorCover_properties K k D nz
  have := generatorProjection_finite K k D nz
  let := lineIntegral K
  have : IsIntegral (c).Xbar := lineIntegral K
  have : IsDominant (w) := (w).isDominant_of_isOpenMap (w).isOpenMap
  have : IsDominant ((w).toNormalization ≫ (w).fromNormalization) := by
    rw [Scheme.Hom.toNormalization_fromNormalization]; infer_instance
  have : IsDominant (w).fromNormalization := IsDominant.of_comp (w).toNormalization _
  have : IsDominant g := by unfold generatorProjection; infer_instance
  exact finiteFreeCharts_coverLiftNeighborhoods g (fun _ : Bool ↦ .of K[X]) (polynomialChart K)
    (polynomialCharts_cover K) (fun i ↦ finiteCoverPIDChart_sections g (polynomialChart K i))

variable {R : Type} [CommRing R]
local notation "Fgt" => sheafCompose (c).Xbar.smallEtaleTopology (forget₂ (ModuleCat.{0} R) Ab)

/-- The coefficient isomorphism used by the compact Shapiro map, before
taking any cohomology. -/
def generatorCompactDirectImageIso (G : Sheaf (V).smallEtaleTopology (ModuleCat.{0} R)) :
    compactAbelianSheaf (c).j ((etaleModuleDirectImage (u) R).obj G) ≅
      (pf).obj (compactAbelianSheaf j G) := by
  have := generatorProjection_finite K k D nz
  exact (Fgt).mapIso (properDirectImageExtensionByZeroIso (generatorProjection_cartesian K k D nz) G)

private theorem generatorCompactShapiro_apply (G : Sheaf (V).smallEtaleTopology (ModuleCat.{0} R))
    (n : ℕ) (x : compactCohomology (c).j ((etaleModuleDirectImage (u) R).obj G) n) :
    letI := generatorProjection_finite K k D nz
    generatorCompactShapiro K k D nz G n x =
      finiteDirectImageCohomology g (generatorProjection_coverLift K k D nz)
        (compactAbelianSheaf j G) n (Sheaf.H.map (generatorCompactDirectImageIso K k D nz G).hom n x) := by
  obtain ⟨intV, fin, et⟩ := generatorCover_properties K k D nz
  rfl

local notation "F₂" => constantModTwoModule (V)
local notation "C!" => compactAbelianSheaf j F₂
local notation "Cπ" => (etaleModuleDirectImage (u) (ZMod 2)).obj F₂
local notation "cmp" => generatorCompactDirectImageIso K k D nz F₂
local notation "negDeck" a:arg => generatorProjectiveTranslation (algebraMap k K (-a))

/-- The inverse translation as an endomorphism of the finite direct image of the
actual compact coefficient sheaf on the generator line. -/
def generatorInverseDeckDirectImage (a : k) : (pf).obj C! ⟶ (pf).obj C! :=
  let b := negDeck a
  let over : b.hom ≫ g = g := generatorProjection_deck K k D nz (-a) _
    (generatorCompactOpen_deck k D (-a))
  let pres := generatorDeckPreservesOpen K k D nz (-a)
  let v := (compactConstantLocalizationAutomorphism j b pres).hom.τ₁
  (directImageDeckIso g b over).hom.app C! ≫ (pf).map v

/-- Shapiro for the chosen generator compactification carries the conjugated
finite direct-image coefficient map to actual inverse translation on compact H¹. -/
theorem generatorCompactShapiro_inverseDeck (a : k) (x : compactCohomology (c).j Cπ 1) :
    generatorCompactShapiro K k D nz F₂ 1
      (Sheaf.H.map ((cmp).hom ≫ generatorInverseDeckDirectImage K k D nz a ≫ (cmp).inv) 1 x) =
    generatorInverseDeckFirstPullback K k D nz a (generatorCompactShapiro K k D nz F₂ 1 x) := by
  have := generatorProjection_finite K k D nz
  let b := negDeck a
  let over : b.hom ≫ g = g := generatorProjection_deck K k D nz (-a) _
    (generatorCompactOpen_deck k D (-a))
  let v := (compactConstantLocalizationAutomorphism j b (generatorDeckPreservesOpen K k D nz (-a))).hom.τ₁
  rw [generatorInverseDeckFirstPullback_eq, generatorCompactShapiro_apply, generatorCompactShapiro_apply,
    ← Sheaf.H.map_comp_apply]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Sheaf.H.map_comp_apply]
  exact finiteDirectImageCohomology_deck g b over (generatorProjection_coverLift K k D nz) v 1 _

local notation "extend" => extensionByZero (c).j (ZMod 2) ⋙
  sheafCompose (c).Xbar.smallEtaleTopology (forget₂ (ModuleCat.{0} (ZMod 2)) Ab)

/-- Equivariance for an endomorphism of the open direct-image sheaf reduces to
one equality of coefficient maps across the proper extension-by-zero isomorphism. -/
theorem generatorCompactShapiro_inverseDeck_of_square (a : k) (d : Cπ ⟶ Cπ)
    (square : (extend).map d ≫ (cmp).hom = (cmp).hom ≫ generatorInverseDeckDirectImage K k D nz a)
    (x : compactCohomology (c).j Cπ 1) :
    generatorCompactShapiro K k D nz F₂ 1 (Sheaf.H.map ((extend).map d) 1 x) =
      generatorInverseDeckFirstPullback K k D nz a (generatorCompactShapiro K k D nz F₂ 1 x) := by
  have eq := congrArg (· ≫ (cmp).inv) square
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at eq
  rw [eq]
  exact generatorCompactShapiro_inverseDeck K k D nz a x

local notation "M" => ModuleCat.{0} (ZMod 2)
local notation "Cmod" => (extensionByZero j (ZMod 2)).obj F₂
local notation "β" a:arg => generatorProjection_deck K k D nz (-a) _ (generatorCompactOpen_deck k D (-a))

/-- The square may be checked on module sheaves with any lift of the binary
coefficient isomorphism. Its underlying map is forced on all geometric stalks. -/
theorem generatorCompactShapiro_inverseDeck_of_module_square (a : k) (d : Cπ ⟶ Cπ)
    (e : (isoRestriction (negDeck a) M).obj Cmod ≅ Cmod)
    (square :
      letI := generatorProjection_finite K k D nz
      let c₀ := properDirectImageExtensionByZeroIso (generatorProjection_cartesian K k D nz) F₂
      (extensionByZero (c).j (ZMod 2)).map d ≫ c₀.hom =
        c₀.hom ≫ (directImageDeckComparison g (negDeck a) (β a) M).hom.app Cmod ≫
          (etaleModuleDirectImage g (ZMod 2)).map e.hom)
    (x : compactCohomology (c).j Cπ 1) :
    generatorCompactShapiro K k D nz F₂ 1 (Sheaf.H.map ((extend).map d) 1 x) =
      generatorInverseDeckFirstPullback K k D nz a (generatorCompactShapiro K k D nz F₂ 1 x) := by
  have := generatorProjection_finite K k D nz
  let U := sheafCompose (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K)).smallEtaleTopology
    (forget₂ M Ab)
  let F := sheafCompose (c).Xbar.smallEtaleTopology (forget₂ M Ab)
  let e' : (isoRestriction (negDeck a) Ab).obj C! ≅ C! := U.mapIso e
  have h := compactBinaryDeckIso_hom j (negDeck a) (generatorDeckPreservesOpen K k D nz (-a)) e'
  apply generatorCompactShapiro_inverseDeck_of_square
  let post (v : (isoRestriction (negDeck a) Ab).obj C! ⟶ C!) :=
    (cmp).hom ≫ (directImageDeckIso g (negDeck a) (β a)).hom.app C! ≫ (pf).map v
  apply Eq.trans _ (congrArg post h)
  have comm := F.congr_map square
  simp only [Functor.map_comp] at comm
  exact comm

/-- On the actual generator compactification, the open direct-image action
of inverse translation agrees under Shapiro with geometric inverse pullback. -/
theorem generatorCompactShapiro_openInverseDeck (a : k) (a₀ : V ≅ V)
    (hi : a₀.hom ≫ j = j ≫ (negDeck a).hom) (ha : a₀.hom ≫ u = u)
    (e : (isoRestriction a₀ M).obj F₂ ≅ F₂) (x : compactCohomology (c).j Cπ 1) :
    generatorCompactShapiro K k D nz F₂ 1
      (Sheaf.H.map ((extend).map ((directImageDeckComparison (u) a₀ ha M).hom.app F₂ ≫
        (etaleModuleDirectImage (u) (ZMod 2)).map e.hom)) 1 x) =
      generatorInverseDeckFirstPullback K k D nz a (generatorCompactShapiro K k D nz F₂ 1 x) := by
  have := generatorProjection_finite K k D nz
  let γ := (openDeckExtensionIso a₀ (negDeck a) hi F₂).symm ≪≫ (extensionByZero j (ZMod 2)).mapIso e
  apply generatorCompactShapiro_inverseDeck_of_module_square K k D nz a _ γ
  exact properDirectImageExtensionByZeroIso_deckMap (generatorProjection_cartesian K k D nz)
    a₀ (negDeck a) hi ha (β a) e.hom

end DimensionGrowth.EtaleCompactSections.ParameterProjectiveLine
