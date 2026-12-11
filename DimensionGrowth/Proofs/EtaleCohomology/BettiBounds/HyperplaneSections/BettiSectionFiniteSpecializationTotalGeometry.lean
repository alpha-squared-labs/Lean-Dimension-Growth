/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionFamilyCharts
public import StacksFrontier.AlgebraicGeometry.Flatness.Flattening.Compactifications
import StacksFrontier.AlgebraicGeometry.Flatness.Compactification.QuasiAffineSource
public import Mathlib.AlgebraicGeometry.Noetherian
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.AffineSpaceSmooth

/-! Geometry of the total affine hyperplane family over its affine parameter
space, before taking the geometric generic or an arithmetic closed fibre. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.BettiIncidenceBaseChange
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 240000

/-- The two smooth total spaces have consecutive dimensions over the ground
field. Both structure maps to the parameter space admit compactifications
with quasi-compact open immersions. -/
structure SectionFamilyTotalGeometry {A Z P K : Scheme.{0}}
    (i : Z ⟶ A) (h : A ⟶ P) (b : P ⟶ K) (t : ℕ) : Prop where
  noetherianAmbient : IsNoetherian A
  noetherianSection : IsNoetherian Z
  compactSection : CompactSpace Z
  immersion : IsClosedImmersion i
  separated : IsSeparated h
  quasiCompact : QuasiCompact h
  finitePresentation : LocallyOfFinitePresentation h
  sectionSeparated : IsSeparated (i ≫ h)
  sectionQuasiCompact : QuasiCompact (i ≫ h)
  sectionFinitePresentation : LocallyOfFinitePresentation (i ≫ h)
  smoothAmbient : SmoothOfRelativeDimension (t+1) (h ≫ b)
  smoothSection : SmoothOfRelativeDimension t (i ≫ h ≫ b)
  ambientCompactification : ∃ J : CompactificationOf (Over.mk h), QuasiCompact J.immersion
  sectionCompactification : ∃ J : CompactificationOf (Over.mk (i ≫ h)), QuasiCompact J.immersion

theorem sectionFamilyTotalGeometry_of_affine {A Z P K : Scheme.{0}}
    [IsAffine A] [IsAffine Z] [IsAffine P] [IsNoetherian A] [IsNoetherian Z]
    (i : Z ⟶ A) [IsClosedImmersion i] (h : A ⟶ P) (b : P ⟶ K)
    (d m : ℕ) [SmoothOfRelativeDimension (d+1) h]
    [SmoothOfRelativeDimension d (i ≫ h)] [SmoothOfRelativeDimension m b] :
    SectionFamilyTotalGeometry i h b (m+d) := by
  have finiteData {U V : Scheme.{0}} (g : U ⟶ V) (n : ℕ) [SmoothOfRelativeDimension n g] :
      LocallyOfFinitePresentation g ∧ LocallyOfFiniteType g := by
    have : Smooth g := SmoothOfRelativeDimension.smooth n g
    exact ⟨inferInstance, inferInstance⟩
  obtain ⟨hfp,hft⟩ := finiteData h (d+1)
  obtain ⟨zfp,zft⟩ := finiteData (i ≫ h) d
  have ha : SmoothOfRelativeDimension ((d+1)+m) (h ≫ b) :=
    smoothOfRelativeDimension_comp _ _ _ _
  have hz : SmoothOfRelativeDimension (d+m) ((i ≫ h) ≫ b) :=
    smoothOfRelativeDimension_comp _ _ _ _
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    by simpa only [show (d+1)+m = (m+d)+1 by omega] using ha,
    by simpa only [Nat.add_comm d m, Category.assoc] using hz,
    exists_quasiCompact_compactificationOf_of_isQuasiAffine h, exists_quasiCompact_compactificationOf_of_isQuasiAffine (i ≫ h)⟩

variable (Ω : Type) [Field Ω] (m : ℕ) {d : ℕ}
variable (j : Fin (d+1)) (a : Fin d ≃ {z : Fin (d+1) // z ≠ j}) (e : Fin (d+1) ≃ Option (Fin d))
local notation "params" => MvPolynomial (Fin m) Ω
variable (u : Fin (d+1) → MvPolynomial (Fin m) Ω)
local notation "projection" n:arg => Spec.algebraMap params (MvPolynomial (Fin n) params)
local notation "inc" => Spec.map (CommRingCat.ofHom (sectionAffineMap (R:=MvPolynomial (Fin m) Ω) j a e u).toRingHom)

/-- The polynomial graph family is smooth over the ground field, in total
dimensions `m+d+1` and `m+d`, for every graph coefficient vector. -/
theorem polynomialSectionTotalGeometry :
    SectionFamilyTotalGeometry (inc) (projection (d+1)) (Spec.algebraMap Ω params) (m+d) := by
  have : SmoothOfRelativeDimension (d+1) (projection (d+1)) := smoothOfRelativeDimension_specMap_C _ _
  have : SmoothOfRelativeDimension d ((inc) ≫ (projection (d+1))) := by
    rw [sectionAffine_structure]
    exact smoothOfRelativeDimension_specMap_C _ _
  have : SmoothOfRelativeDimension m (Spec.algebraMap Ω params) := smoothOfRelativeDimension_specMap_C _ _
  exact sectionFamilyTotalGeometry_of_affine _ _ _ d m

end DimensionGrowth.BettiIncidenceBaseChange
