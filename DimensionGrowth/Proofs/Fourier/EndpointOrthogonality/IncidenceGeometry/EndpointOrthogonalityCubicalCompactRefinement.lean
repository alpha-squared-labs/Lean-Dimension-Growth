/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactRefinementGroups
public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierBirationalCubeSource
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveModelComparison
public import StacksFrontier.AlgebraicGeometry.Morphisms.Closure.SchemeTheoreticallyDense
public import StacksFrontier.AlgebraicGeometry.Morphisms.Closure.ImmersionImage

/-! Compact cohomology on a proper refinement with finite coordinates in
any relative product of projective lines. The coefficient ring, precision
diagram and degree are arbitrary. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleLinearHom
open scoped AlgebraicGeometry
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K R : Type} [Field K] [CommRing R] {U A : Scheme.{0}}
    (p : A ⟶ Spec (.of K)) [IsProper p] (j : U ⟶ A) [IsOpenImmersion j] [QuasiCompact j]
    {J : Type*} [Category* J] (F : J ⥤ ModSheaf U R)
    (ann : ∀ t, ∃ m : ℕ, 0 < m ∧ m • 𝟙 (F.obj t) = 0)
local notation "H" j':arg d:arg => fourierCompactModuleFunctor j' R d
local notation "L" => (projectiveLine K ↘ Spec (.of K))

theorem denseImmersion_open {X Y : Scheme.{0}} (v : X ⟶ Y) [QuasiCompact v]
    [IsImmersion v] [IsSchemeTheoreticallyDominant v] : IsOpenImmersion v := by
  have : IsIso v.imageι := (isSchemeTheoreticallyDominant_iff_isIso_imageι v).mp inferInstance
  rw [← v.toImage_imageι]
  infer_instance

include p ann in
private theorem affineRefinement {B : Scheme.{0}} (i : U ⟶ B) [IsOpenImmersion i] [QuasiCompact i]
    [IsDominant i] (h : B ⟶ A) [IsProper h] [IsAffineHom h] (w : i ≫ h = j) (d : ℕ) :
    Nonempty (F ⋙ H i d ≅ F ⋙ H j d) := by
  have : IsIso (⊤ : B.Opens).ι := isIso_of_isOpenImmersion_of_opensRange_eq_top _ (Scheme.Opens.opensRange_ι _)
  exact ⟨twoChartCompactModules i j h (sharedOpen_isPullback i j h w) p F ⊤ ⊤ (by simp) ann d⟩

include ann in
/-- Successive coordinate projections can be factored through their
schematic images without losing the entire marked open or its torsion
coefficient diagram. -/
theorem relativeLineTower_compactGroups (n d : ℕ) :
    ∀ {B : Scheme.{0}} (i : U ⟶ B) [IsOpenImmersion i] [QuasiCompact i] [IsSchemeTheoreticallyDominant i]
      (h : B ⟶ (fourierRelativeLineTower p n).left) [IsFinite h],
      i ≫ h ≫ (fourierRelativeLineTower p n).hom = j →
      Nonempty (F ⋙ H i d ≅ F ⋙ H j d) := by
  have : IsProper (L) := projectiveLine_isProper_inst K
  induction n with
  | zero =>
    intro B i _ _ _ h _ w
    let a : B ⟶ A := h
    have : IsFinite a := inferInstanceAs (IsFinite h)
    change i ≫ a ≫ 𝟙 A = j at w
    exact affineRefinement p j F ann i a (by simpa only [Category.comp_id] using w) d
  | succ n ih =>
    intro B i _ _ _ h _ w
    let T := fourierRelativeLineTower p n
    let s := T.hom ≫ p
    let r := h ≫ pullback.fst s (L)
    have : IsProper r := inferInstanceAs (IsProper (h ≫ pullback.fst s (L)))
    let ν := r.toImage
    let c := r.imageι
    let g := c ≫ T.hom
    have : IsProper T.hom := fourierRelativeLineTower_proper p n
    have : IsProper (ν ≫ c) := r.toImage_imageι.symm ▸ inferInstanceAs (IsProper r)
    have : IsProper ν := IsProper.of_comp ν c
    have : IsProper g := inferInstanceAs (IsProper (c ≫ T.hom))
    have : IsSchemeTheoreticallyDominant ν := isSchemeTheoreticallyDominant_toImage_of_quasiCompact r
    let t := i ≫ ν
    have fac : t ≫ g = j := by
      change (i ≫ ν) ≫ c ≫ T.hom = j
      rw [Category.assoc, ← Category.assoc ν, r.toImage_imageι, Category.assoc]
      exact w
    have : IsImmersion (t ≫ g) := fac ▸ inferInstanceAs (IsImmersion j)
    have : IsImmersion t := IsImmersion.of_comp t g
    have : IsOpenImmersion t := denseImmersion_open t
    obtain ⟨e⟩ := ih t c fac
    let O := (projectiveLineXChart K).opensRange
    let V := (projectiveLineYChart K).opensRange
    have : IsAffine O.toScheme := isAffineOpen_opensRange _
    have : IsAffine V.toScheme := isAffineOpen_opensRange _
    let pre (Z : (projectiveLine K).Opens) := h ⁻¹ᵁ ((pullback.snd s (L)) ⁻¹ᵁ Z)
    have aff (Z : (projectiveLine K).Opens) [IsAffine Z.toScheme] : IsAffineHom ((pre Z).ι ≫ ν) := by
      have : IsAffineHom (((pre Z).ι ≫ ν) ≫ c) := by
        rw [Category.assoc, show ν ≫ c = r from r.toImage_imageι]
        exact fourierGraph_relativeAffineChart s (L) h Z
      exact IsAffineHom.of_comp ((pre Z).ι ≫ ν) c
    have := aff O
    have := aff V
    have cov : pre O ⊔ pre V = ⊤ := by
      change (h ≫ pullback.snd s (L)) ⁻¹ᵁ (O ⊔ V) = ⊤
      rw [show O ⊔ V = ⊤ from fourierRelativeLine_chartCover K]
      rfl
    exact ⟨twoChartCompactModules i t ν (sharedOpen_isPullback i t ν rfl) (g ≫ p) F _ _ cov ann d ≪≫ e⟩

include ann in
/-- A finite morphism into the relative product suffices even if the
original compactification has components or nilpotents on its boundary. -/
theorem finiteRelativeCube_compactGroups (n d : ℕ) {B : Scheme.{0}} (i : U ⟶ B)
    [IsOpenImmersion i] [QuasiCompact i] (h : B ⟶ (fourierRelativeLineTower p n).left) [IsFinite h]
    (w : i ≫ h ≫ (fourierRelativeLineTower p n).hom = j) :
    Nonempty (F ⋙ H i d ≅ F ⋙ H j d) := by
  let ν := i.toImage
  let c := i.imageι
  have : IsSchemeTheoreticallyDominant ν := isSchemeTheoreticallyDominant_toImage_of_quasiCompact i
  have : IsProper (fourierRelativeLineTower p n).hom := fourierRelativeLineTower_proper p n
  let q := (h ≫ (fourierRelativeLineTower p n).hom) ≫ p
  obtain ⟨a⟩ := affineRefinement q i F ann ν c i.toImage_imageι d
  have eq : ν ≫ (c ≫ h) ≫ (fourierRelativeLineTower p n).hom = j := by
    rw [Category.assoc, ← Category.assoc ν, i.toImage_imageι]; exact w
  obtain ⟨b⟩ := relativeLineTower_compactGroups p j F ann n d ν (c ≫ h) eq
  exact ⟨a.symm ≪≫ b⟩

include ann in
/-- A proper model finite over an absolute product of lines compares to
every proper target model to which it maps, in all degrees and preserving
the actual transitions. -/
theorem finiteCubeSource_compactGroups {B : Scheme.{0}} (i : U ⟶ B) [IsOpenImmersion i] [QuasiCompact i]
    (g : B ⟶ A) (w : i ≫ g = j) (n : ℕ) (h : B ⟶ (fourierGluedCube K n).Xbar) [IsFinite h]
    (base : h ≫ (fourierGluedCube K n).p = g ≫ p) (d : ℕ) :
    Nonempty (F ⋙ H i d ≅ F ⋙ H j d) := by
  obtain ⟨l,sq⟩ := fourierRelativeLineTower_cartesian p n
  let v := sq.lift h g base
  have : IsSeparated l := MorphismProperty.of_isPullback sq.flip (inferInstance : IsSeparated p)
  have : IsFinite (v ≫ l) := by rw [show v ≫ l = h from sq.lift_fst ..]; infer_instance
  have : IsFinite v := IsFinite.of_comp v l
  exact finiteRelativeCube_compactGroups p j F ann n d i v (by rw [show v ≫ _ = g from sq.lift_snd .., w])

end DimensionGrowth.EndpointOrthogonality
