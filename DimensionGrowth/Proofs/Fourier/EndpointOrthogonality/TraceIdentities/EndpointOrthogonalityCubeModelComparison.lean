/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointOrthogonalityCubicalCompactRefinement

/-! Compact modules on any two models of the same marked open admitting
finite projective-line coordinates, without conditions on boundary dimension. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EndpointOrthogonality
open EtaleLinearHom
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K R : Type} [Field K] [CommRing R] {U X Y Z : Scheme.{0}}
  (p : X ⟶ Spec (.of K)) [IsProper p] (q : Y ⟶ Spec (.of K)) [IsProper q]
  (i : U ⟶ X) [IsOpenImmersion i] [QuasiCompact i]
  (j : U ⟶ Y) [IsOpenImmersion j] [QuasiCompact j] (w : i ≫ p = j ≫ q)
  {J : Type*} [Category* J] (F : J ⥤ ModSheaf U R)
  (ann : ∀ t, ∃ m : ℕ, 0 < m ∧ m • 𝟙 (F.obj t) = 0)
local notation "H" u:arg d:arg => fourierCompactModuleFunctor u R d
local notation "C" n:arg => fourierGluedCube K n

omit [IsProper q] in
include ann in
/-- The graph over the first model has finite relative coordinates as
soon as the second model has finite absolute coordinates. -/
theorem compactGraphProjection {Z : Scheme.{0}} (k : U ⟶ Z) [IsOpenImmersion k] [QuasiCompact k]
    (l : Z ⟶ pullback p q) [IsFinite l] (wi : k ≫ l ≫ pullback.fst p q = i)
    (n : ℕ) (b : Y ⟶ (C n).Xbar) [IsFinite b] (hb : b ≫ (C n).p = q) (d : ℕ) :
    Nonempty (F ⋙ H k d ≅ F ⋙ H i d) := by
  obtain ⟨t,Ht⟩ := fourierRelativeLineTower_cartesian p n
  let a := pullback.snd p q ≫ b
  have wb : a ≫ (C n).p = pullback.fst p q ≫ p := by rw [Category.assoc,hb,pullback.condition]
  let v := Ht.lift a (pullback.fst p q) wb
  have snd : v ≫ (fourierRelativeLineTower p n).hom = pullback.fst p q := Ht.lift_snd ..
  have sq : IsPullback (pullback.snd p q) v b t := by
    apply IsPullback.of_bot _ (Ht.lift_fst _ _ _).symm Ht
    rw [snd,hb]
    exact (IsPullback.of_hasPullback p q).flip
  have : IsFinite v := MorphismProperty.of_isPullback sq (inferInstance : IsFinite b)
  exact finiteRelativeCube_compactGroups p i F ann n d k (l ≫ v) (by rw [Category.assoc,snd]; exact wi)

omit [IsProper p] [IsOpenImmersion j] [QuasiCompact j] in
include w in
/-- Closing the graph produces a common dense marked open. The two
presentations of the graph are finite over the two orders of the product. -/
theorem exists_sharedCompactGraph :
    ∃ (Z : Scheme.{0}) (k : U ⟶ Z) (_ : IsOpenImmersion k) (_ : QuasiCompact k)
      (_ : IsSchemeTheoreticallyDominant k)
      (a : Z ⟶ pullback p q) (_ : IsFinite a) (b : Z ⟶ pullback q p) (_ : IsFinite b),
      k ≫ a ≫ pullback.fst p q = i ∧ k ≫ b ≫ pullback.fst q p = j := by
  let v := pullback.lift i j w
  have wi : v ≫ pullback.fst p q = i := pullback.lift_fst ..
  have wj : v ≫ pullback.snd p q = j := pullback.lift_snd ..
  have : IsImmersion (v ≫ pullback.fst p q) := wi ▸ inferInstanceAs (IsImmersion i)
  have : IsImmersion v := IsImmersion.of_comp v (pullback.fst p q)
  have : QuasiCompact (v ≫ pullback.fst p q) := wi ▸ inferInstanceAs (QuasiCompact i)
  have : QuasiCompact v := QuasiCompact.of_comp v (pullback.fst p q)
  have left : v.toImage ≫ v.imageι ≫ pullback.fst p q = i := by rw [← Category.assoc,v.toImage_imageι,wi]
  let c := v.imageι ≫ (pullbackSymmetry p q).hom
  have right : v.toImage ≫ c ≫ pullback.fst q p = j := by
    dsimp only [c]
    rw [Category.assoc,pullbackSymmetry_hom_comp_fst,← Category.assoc,v.toImage_imageι,wj]
  exact ⟨_,v.toImage,inferInstance,inferInstance,isSchemeTheoreticallyDominant_toImage_of_quasiCompact v,
    v.imageι,inferInstance,c,inferInstance,left,right⟩

include w ann in
/-- A single graph closure compares the two true compact diagrams in each
degree. Both compactifications may be nonreduced and reducible. -/
theorem cubeModels_compactGroups (m : ℕ) (a : X ⟶ (C m).Xbar) [IsFinite a] (ha : a ≫ (C m).p = p)
    (n : ℕ) (b : Y ⟶ (C n).Xbar) [IsFinite b] (hb : b ≫ (C n).p = q) (d : ℕ) :
    Nonempty (F ⋙ H i d ≅ F ⋙ H j d) := by
  obtain ⟨Z,k,_,_,_,a',_,b',_,left,right⟩ := exists_sharedCompactGraph p q i j w
  obtain ⟨e⟩ := compactGraphProjection p q i F ann k a' left n b hb d
  obtain ⟨e'⟩ := compactGraphProjection q p j F ann k b' right m a ha d
  exact ⟨e.symm ≪≫ e'⟩

end DimensionGrowth.EndpointOrthogonality
