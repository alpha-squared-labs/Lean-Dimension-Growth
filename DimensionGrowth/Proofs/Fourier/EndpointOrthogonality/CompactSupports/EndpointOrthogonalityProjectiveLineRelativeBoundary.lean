/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityRelativeSectionBoundary
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityStandardLineGeometricFibre
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.AffineCharts.EndpointOrthogonalityAffineLineTateLow

/-! The actual projective completion of the free affine line has a boundary
finite over the parameters after every base change. Starting in degree one
its compact image for coefficients pulled up from the base agrees with the
ordinary projective-line higher direct image on the same base. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.EndpointOrthogonality
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine EtaleBaseChange
attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem cartesian_range_snd {V U W X : Scheme.{0}} {a : V ⟶ U} {b : V ⟶ W}
    {j : U ⟶ X} {g : W ⟶ X} (sq : IsPullback a b j g) : Set.range b = g ⁻¹' Set.range j := by
  calc
    Set.range b = Set.range (sq.isoPullback.hom ≫ pullback.snd j g) := congrArg (fun m : V ⟶ W ↦ Set.range m) sq.isoPullback_hom_snd.symm
    _ = Set.range (pullback.snd j g) := sq.isoPullback.hom.surjective.range_comp _
    _ = _ := Scheme.Pullback.range_snd j g

variable (K : Type) [Field K] [IsAlgClosed K]
local instance : IsProper (lineBase K) := lineProper K
local instance : LocallyOfFiniteType (lineBase K) := (lineProper K).toLocallyOfFiniteType
local notation "T" => standardLineProjectiveCompactification K
local notation "∞ₛ" => curveClosedPoint (lineBase K) (infinityClosedPoint K)
local notation "π" S:arg => standardCompactLineProjection S
variable (A : Type) [CommRing A] [Algebra K A]
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap K A))
local notation "W" => standardLineBaseCompactification K A (T)
local notation "bar" => pullback.fst (T).p (g)
local notation "atInf" => pullback.snd (∞ₛ) (bar)

private theorem infinitySection : IsIso ((atInf) ≫ (W).p) := by
  let q := (IsPullback.of_hasPullback (∞ₛ) (bar)).paste_vert (IsPullback.of_hasPullback (T).p (g))
  have w : (∞ₛ) ≫ (T).p = 𝟙 _ := pointOfClosedPoint_comp (lineBase K) _ (infinityClosedPoint K).property
  have : IsIso ((∞ₛ) ≫ (T).p) := w ▸ inferInstanceAs (IsIso (𝟙 (Spec (.of K))))
  exact q.isIso_snd_of_isIso

/-- In the base-changed projective compactification, the complement of the
finite infinity section is the original open affine polynomial chart. -/
theorem standardLineRelative_infinityCover (x : (W).Xbar) (out : x ∉ Set.range (atInf)) :
    x ∈ Set.range (W).j := by
  rw [cartesian_range_snd (standardLineOpenCartesian K A (T))]
  rw [Scheme.Pullback.range_snd] at out
  change (bar) x ∈ Set.range (T).j
  rw [standardLineProjective_chart_of_commRing]
  by_contra h
  apply out
  refine ⟨default,?_⟩
  exact (pointOfClosedPoint_apply (lineBase K) _ (infinityClosedPoint K).property default).trans
    ((notMem_parameterLineChart_iff K _).mp h).symm

private theorem infinityDisjoint (z : (pullback (∞ₛ) (bar) : Scheme)) : (atInf) z ∉ Set.range (W).j := by
  rw [cartesian_range_snd (standardLineOpenCartesian K A (T))]
  change (bar) ((atInf) z) ∉ Set.range (T).j
  rw [standardLineProjective_chart_of_commRing]
  apply (notMem_parameterLineChart_iff K _).mpr
  change ((atInf) ≫ (bar)) z = _
  rw [← pullback.condition]
  exact pointOfClosedPoint_apply (lineBase K) _ (infinityClosedPoint K).property _

variable {Λ : Type} [CommRing Λ] (G : Sheaf (Spec (.of A)).smallEtaleTopology (ModuleCat.{0} Λ))
local notation "M" => ModuleCat.{0} Λ
local notation "pb" u:arg => arithmeticPullback u M

/-- An isomorphism on the original parameter scheme, with arbitrary
residual module sheaf there and no proper-base-change hypothesis. -/
@[no_expose] def standardLineRelative_compactEqProjective (d : ℕ) :
    (chartCompactHigherImage (W) Λ (d+2)).obj ((pb (π A)).obj G) ≅
      ((push (W).p Λ).rightDerived (d+2)).obj ((pb (W).p).obj G) := by
  have := infinitySection K A
  let F := (pb (W).p).obj G
  let e := (arithmeticPullbackComp M (W).j (W).p).app G
  have over : (W).j ≫ (W).p = π A := (W).obj.ι_π
  let h := eqToIso (congrArg (fun u ↦ (pb u).obj G) over.symm) ≪≫ e
  exact (chartCompactHigherImage (W) Λ (d+2)).mapIso h ≪≫
    finiteBoundary_relativeCompactHigher (W).p (W).j (atInf) (standardLineRelative_infinityCover K A) F d

/-- In every strictly positive degree, relative compact image on the
affine line agrees with ordinary relative cohomology of the complete line. -/
@[no_expose] def standardLineRelative_compactEqProjective_pos (d : ℕ) :
    (chartCompactHigherImage (W) Λ (d+1)).obj ((pb (π A)).obj G) ≅
      ((push (W).p Λ).rightDerived (d+1)).obj ((pb (W).p).obj G) := by
  cases d with
  | succ n => exact standardLineRelative_compactEqProjective K A G n
  | zero =>
    have := infinitySection K A
    let e := (arithmeticPullbackComp M (W).j (W).p).app G
    have over : (W).j ≫ (W).p = π A := (W).obj.ι_π
    let h := eqToIso (congrArg (fun u ↦ (pb u).obj G) over.symm) ≪≫ e
    exact (chartCompactHigherImage (W) Λ 1).mapIso h ≪≫ sectionBoundary_relativeCompactFirst
      (W).p (W).j (atInf) (standardLineRelative_infinityCover K A) (infinityDisjoint K A) G

end DimensionGrowth.EndpointOrthogonality
