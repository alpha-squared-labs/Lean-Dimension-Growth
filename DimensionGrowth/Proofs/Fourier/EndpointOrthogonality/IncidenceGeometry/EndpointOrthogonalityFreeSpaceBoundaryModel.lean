/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ClosedFibres.EndpointOrthogonalityClosedFreeSpaceShift
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityOpenCompactConcentration
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityOpenBoundaryComposition
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.CompactSupports.EndpointOrthogonalityCompactModelTower

/-! The very same iterated projective-line compactification of the free
coordinates extends across any compactification of the affine parameters. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth.EndpointOrthogonality
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (K A : Type) [Field K] [CommRing A] [Algebra K A]
  {S : Scheme.{0}} (j : Spec (.of A) ⟶ S) [IsOpenImmersion j] [QuasiCompact j]
  (s : S ⟶ Spec (.of K)) [IsProper s] (base : j ≫ s = Spec.algebraMap K A)
local notation "C" n:arg => freeSpaceLineModel K A n
local notation "L" => standardLineProjectiveCompactification K
local notation "g" => Spec.algebraMap K A

include s base in
/-- Extend each geometric projective line across the parameter boundary.
The resulting proper family restricts scheme-theoretically to the original
free-space model, in any number of coordinates. -/
theorem freeSpaceParameterExtension (R : Type) [CommRing R] (n : ℕ) :
    ∃ (W : Scheme.{0}) (a : (C n).Xbar ⟶ W) (_ : IsOpenImmersion a) (_ : QuasiCompact a)
      (p : W ⟶ S) (_ : IsProper p), IsPullback (C n).p a j p ∧ OpenBoundaryVanishing R a j p ∧
        (CompactModelTower K s → CompactModelTower K (p ≫ s)) := by
  induction n with
  | zero =>
    refine ⟨S,j,inferInstance,inferInstance,𝟙 S,inferInstance,?_,openBoundary_id R j,fun h ↦ by simpa using h⟩
    exact (IsPullback.of_id_snd (f := j)).flip
  | succ n ih =>
    obtain ⟨W,a,_,_,p,_,sq,boundary,cert⟩ := ih
    let b := (C n).p ≫ (g)
    let c := p ≫ s
    have fac : a ≫ c = b := by
      dsimp only [b,c]
      rw [← Category.assoc,← sq.w,Category.assoc,base]
    let u := pullback.snd (L).p b
    let v := pullback.snd (L).p c
    let a' := pullback.lift (pullback.fst (L).p b) (u ≫ a) (by
      rw [Category.assoc,fac]
      exact pullback.condition)
    have top : IsPullback u a' a v := by
      apply IsPullback.flip
      have fst : a' ≫ pullback.fst (L).p c = pullback.fst (L).p b := pullback.lift_fst ..
      have snd : a' ≫ v = u ≫ a := pullback.lift_snd ..
      apply IsPullback.of_right (h₁₂ := pullback.fst (L).p c) (h₂₂ := c) _ snd
        (IsPullback.of_hasPullback (L).p c)
      rw [fst,fac]
      exact IsPullback.of_hasPullback (L).p b
    have : IsOpenImmersion a' := MorphismProperty.of_isPullback top (inferInstance : IsOpenImmersion a)
    have : QuasiCompact a' := MorphismProperty.of_isPullback top (inferInstance : QuasiCompact a)
    obtain ⟨O,D,_,_,cover⟩ := projectiveLine_relativeCharts K c (IsPullback.of_hasPullback (L).p c)
    have step := openBoundary_twoCharts R a' a top O D cover
    refine ⟨_,a',inferInstance,inferInstance,v ≫ p,inferInstance,top.paste_horiz sq,
      openBoundary_comp R a' a j v p step boundary,?_⟩
    intro tower
    rw [Category.assoc]
    exact .step v (p ≫ s) O D cover (cert tower)

end DimensionGrowth.EndpointOrthogonality
