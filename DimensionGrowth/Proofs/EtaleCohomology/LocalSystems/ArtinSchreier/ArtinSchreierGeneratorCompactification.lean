/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierBoundaryFirst
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleIntegralParameterCoverCohomology
public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Models.EtaleCurveGenericMapExtension

/-! Comparison over the base field of the normalization compactification
and the projective line in the Artin–Schreier generator coordinate. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Polynomial
namespace DimensionGrowth.EtaleCompactSections

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] {U X Y : Scheme.{0}}

/-- A map on a nonempty open of a smooth integral curve extends into a proper
target over the field, agreeing on the specified open immersion. -/
theorem smoothCurve_extendOpenMap [IsIntegral U] [IsIntegral X]
    (j : U ⟶ X) [IsOpenImmersion j] (v : U ⟶ Y)
    (p : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 p] (dim : topologicalKrullDim X ≤ 1)
    (s : Y ⟶ Spec (.of K)) [IsProper s] (over : j ≫ p = v ≫ s) :
    ∃ f : X ⟶ Y, f ≫ s = p ∧ j ≫ f = v := by
  let η := U.fromSpecStalk (genericPoint U)
  let l := Spec.map j.functionFieldMap
  let u := inv l ≫ η
  have w : u ≫ j = X.fromSpecStalk (genericPoint X) := by
    change (inv l ≫ η) ≫ j = _
    rw [Category.assoc, ← j.SpecMap_functionFieldMap_fromSpecStalk, IsIso.inv_hom_id_assoc]
  obtain ⟨f,hf,he⟩ := smoothCurve_extendGenericMap p dim s (u ≫ v) (by
    rw [Category.assoc, ← over, ← Category.assoc, w])
  refine ⟨f,hf,ext_of_isDominant_of_isSeparated s (by rw [Category.assoc,hf,over]) η ?_⟩
  have hu : l ≫ u = η := IsIso.hom_inv_id_assoc l η
  calc
    η ≫ j ≫ f = l ≫ X.fromSpecStalk (genericPoint X) ≫ f := by
      rw [← Category.assoc, ← j.SpecMap_functionFieldMap_fromSpecStalk, Category.assoc]
    _ = η ≫ v := by rw [he, ← Category.assoc,hu]

/-- Two smooth proper integral curves compactifying the same open over K
are isomorphic by an isomorphism restricting to the specified identity. -/
theorem smoothCurve_compactificationIso [IsIntegral U] [IsIntegral X] [IsIntegral Y]
    (j : U ⟶ X) [IsOpenImmersion j] (i : U ⟶ Y) [IsOpenImmersion i]
    (p : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 p] [IsProper p]
    (s : Y ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 s] [IsProper s]
    (dx : topologicalKrullDim X ≤ 1) (dy : topologicalKrullDim Y ≤ 1) (over : j ≫ p = i ≫ s) :
    ∃ e : X ≅ Y, e.hom ≫ s = p ∧ j ≫ e.hom = i := by
  obtain ⟨f,hf,fj⟩ := smoothCurve_extendOpenMap j i p dx s over
  obtain ⟨g,hg,gi⟩ := smoothCurve_extendOpenMap i j s dy p over.symm
  refine ⟨⟨f,g,?_,?_⟩,hf,fj⟩
  · apply ext_of_isDominant_of_isSeparated p (by rw [Category.assoc,hg,hf,Category.id_comp]) j
    rw [← Category.assoc,fj,gi,Category.comp_id]
  · apply ext_of_isDominant_of_isSeparated s (by rw [Category.assoc,hf,hg,Category.id_comp]) i
    rw [← Category.assoc,gi,fj,Category.comp_id]

end DimensionGrowth.EtaleCompactSections

namespace DimensionGrowth.EtaleCompactSections.ParameterProjectiveLine
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] MvPolynomial.gradedAlgebra
open ArtinSchreierTwist
variable (K k : Type) [Field K] [Field k] [Fintype k] (D : K[X])
local notation "T" => (X ^ Fintype.card k - X : K[X])
local notation "A" => Localization.Away D
local notation "t" => algebraMap K[X] A X
local notation "E" => Cover k t
local notation "u" => Spec.map (CommRingCat.ofHom (AdjoinRoot.of (equation k t)))
local notation "c" => parameterCompactification K D
local notation "w" => u ≫ (c).j
local notation "jz" => generatorCompactOpen K k D

/-- Both structure maps on the original affine cover fix every constant of K. -/
theorem generatorCompactOpen_over : (jz) ≫ lineBase K = (u) ≫ parameterStructure D := by
  let e := (parameterCover_localization k D).choose
  change (Spec.map e.toCommRingCatIso.inv ≫ (parameterCompactification K (D.comp T)).j) ≫
    (parameterCompactification K (D.comp T)).p = _
  rw [Category.assoc,(parameterCompactification K (D.comp T)).obj.ι_π]
  unfold parameterStructure parameterInclusion
  simp only [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  ext x
  change e.symm (algebraMap K[X] (Localization.Away (D.comp T)) (C x)) =
    AdjoinRoot.of _ (algebraMap K[X] A (C x))
  apply e.injective
  rw [e.apply_symm_apply,(parameterCover_localization k D).choose_spec.1,C_comp]

variable [IsAlgClosed K] [NeZero (2:K)] [Algebra k K]
attribute [local instance] finiteCoverNormalization_open

omit [IsAlgClosed K] [NeZero (2:K)] in
theorem generatorCover_properties (nz : D ≠ 0) :
    IsIntegral (Spec (.of E)) ∧ IsFinite (u) ∧ Etale (u) := by
  let : IsDomain A := Localization.Away.isDomain nz
  let : IsDomain (Localization.Away (D.comp T)) :=
    Localization.Away.isDomain (generatorPolynomial_comp_ne_zero K k D nz)
  let e := (parameterCover_localization k D).choose
  let : IsDomain E := Function.Injective.isDomain e.toRingHom e.injective
  obtain ⟨et,⟨basis⟩⟩ := finiteEtale_fibre k A t
  let : Module.Finite A E := Module.Finite.of_basis basis
  let : IsFinite (u) := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  let : Etale (u) := (ArtinSchreierTwist.siteObject k t et).prop
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- The relative normalization over the t-line is the proper z-line, by
an isomorphism agreeing with the original affine cover in both models. -/
theorem generatorNormalizationIso (nz : D ≠ 0) :
    ∃ f : (w).normalization ≅ Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K),
      f.hom ≫ lineBase K = (w).fromNormalization ≫ (c).p ∧ (w).toNormalization ≫ f.hom = jz := by
  obtain ⟨intV,fin,et⟩ := generatorCover_properties K k D nz
  let : IsFinite (w).fromNormalization := parameterCover_normalization_finite K D (u)
  obtain ⟨dim,sm⟩ := integralParameterCover_smooth D (u)
  let := sm
  let := lineIntegral K
  let := lineProper K
  let := lineSmooth K
  apply smoothCurve_compactificationIso (w).toNormalization (jz) ((w).fromNormalization ≫ (c).p)
    (lineBase K) dim.le (lineDimension K).le
  rw [← Category.assoc,Scheme.Hom.toNormalization_fromNormalization,Category.assoc,
    (c).obj.ι_π,generatorCompactOpen_over]

/-- The finite map from the compact generator line to the compact parameter line. -/
def generatorProjection (nz : D ≠ 0) :
    Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K) ⟶ (c).Xbar :=
  (generatorNormalizationIso K k D nz).choose.inv ≫ (w).fromNormalization

theorem generatorProjection_cartesian (nz : D ≠ 0) :
    IsPullback (u) (jz) (c).j (generatorProjection K k D nz) := by
  obtain ⟨_,fin,_⟩ := generatorCover_properties K k D nz
  let f := (generatorNormalizationIso K k D nz).choose
  have open_eq := (generatorNormalizationIso K k D nz).choose_spec.2
  apply (finiteCoverNormalization_isPullback (u) (c).j).flip.of_iso
    (Iso.refl _) (Iso.refl _) f (Iso.refl _) <;> simp [generatorProjection,f,open_eq]

/-- Any extension of a deck morphism to the complete generator line
preserves the finite map, including on the ramified boundary. -/
theorem generatorProjection_deck (nz : D ≠ 0) (a : k)
    (h : Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K) ⟶
      Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K))
    (overOpen : Spec.map (CommRingCat.ofHom (deck k t a).val) ≫ (jz) = (jz) ≫ h) :
    h ≫ generatorProjection K k D nz = generatorProjection K k D nz := by
  let g := generatorProjection K k D nz
  let δ := Spec.map (CommRingCat.ofHom (deck k t a).val)
  obtain ⟨intV,_,_⟩ := generatorCover_properties K k D nz
  let := lineIntegral K
  have : (c).Xbar.IsSeparated := ⟨by
    rw [← terminal.comp_from (c).p]
    infer_instance⟩
  have fixes : δ ≫ (u) = (u) := by
    rw [show δ = Spec.map (CommRingCat.ofHom (deck k t a).val) from rfl,← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (deck k t a).property)
  have onOpen := (generatorProjection_cartesian K k D nz).w
  apply ext_of_isDominant (jz)
  change (jz) ≫ h ≫ g = (jz) ≫ g
  rw [← Category.assoc,← overOpen,Category.assoc,← onOpen,← Category.assoc,fixes]

/-- Direct image from the actual additive cover computes cohomology on the
specified generator line. The finite morphism to the parameter line is the
normalization map transported by the open-preserving comparison. -/
def generatorCompactShapiro (nz : D ≠ 0) {R : Type} [CommRing R]
    (G : Sheaf (Spec (.of E)).smallEtaleTopology (ModuleCat.{0} R)) (n : ℕ) :
    compactCohomology (c).j ((etaleModuleDirectImage (u) R).obj G) n ≃+
      compactCohomology (jz) G n := by
  let f := (generatorNormalizationIso K k D nz).choose
  obtain ⟨intV,fin,et⟩ := generatorCover_properties K k D nz
  have : IsFinite (w).fromNormalization := parameterCover_normalization_finite K D (u)
  let g := f.inv ≫ (w).fromNormalization
  have : IsFinite g := inferInstanceAs (IsFinite (f.inv ≫ (w).fromNormalization))
  let := lineIntegral K
  have : IsIntegral (c).Xbar := lineIntegral K
  have : IsDominant (w) := (w).isDominant_of_isOpenMap (w).isOpenMap
  have : IsDominant ((w).toNormalization ≫ (w).fromNormalization) := by
    rw [Scheme.Hom.toNormalization_fromNormalization]; infer_instance
  have : IsDominant (w).fromNormalization := IsDominant.of_comp (w).toNormalization _
  have : IsDominant g := inferInstanceAs (IsDominant (f.inv ≫ (w).fromNormalization))
  have square : IsPullback (u) (jz) (c).j g := generatorProjection_cartesian K k D nz
  have lift := finiteFreeCharts_coverLiftNeighborhoods g (fun _ : Bool ↦ .of K[X])
    (polynomialChart K) (polynomialCharts_cover K) (fun i ↦ finiteCoverPIDChart_sections g (polynomialChart K i))
  let forget := sheafCompose (c).Xbar.smallEtaleTopology (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0})
  let cmp := forget.mapIso (properDirectImageExtensionByZeroIso square G)
  exact ((Sheaf.functorH.{0} _ n).mapIso cmp).addCommGroupIsoToAddEquiv.trans
    (finiteDirectImageCohomology g lift (compactAbelianSheaf (jz) G) n)

end DimensionGrowth.EtaleCompactSections.ParameterProjectiveLine
