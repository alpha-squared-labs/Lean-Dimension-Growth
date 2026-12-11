/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothBaseChange.Unconditional
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.BaseChangeEtaleLocal
public import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.Smooth.StandardSmooth

/-! Higher direct image on the universal hyperplane, in the abelian small étale
topos. The hyperplane inclusion itself need not be smooth. Its projection to
the spatial scheme and the ambient projection are smooth, which suffices by
pasting. On a normalized spatial chart the intercept elimination gives both
smoothness proofs directly. -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open Stacks.EtaleCohomology Opposite

namespace DimensionGrowth.BettiIncidenceBaseChange

universe u

/-- Exchange for the relative inclusion of two smooth families over the same
spatial scheme. It holds for the canonical base change map in each degree. -/
theorem universalExchange
    {X X₁ X₂ P P₁ P₂ : Scheme.{u}} (f : X ⟶ P) (f₁ : X₁ ⟶ P₁) (f₂ : X₂ ⟶ P₂)
    (b : P₁ ⟶ P) (i : P₂ ⟶ P₁) (v : X₁ ⟶ X) (u' : X₂ ⟶ X₁)
    (outer : IsPullback f₁ v b f) (inner : IsPullback f₂ u' i f₁)
    [Smooth b] [Smooth (i ≫ b)] [QuasiCompact f] [QuasiSeparated f]
    (F : Sheaf (smallEtaleTopology X) Ab.{u+1}) (tors : ∀ (t : GeometricPoint X) (a : (smallEtaleStalkAb t.hom).obj F),
      ∃ n : ℕ, 0 < n ∧ IsUnit ((n : ℤ) : Γ(P, ⊤)) ∧ n • a = 0) (q : ℕ) :
    IsIso ((higherBaseChangeMapAb i f₁ f₂ u' inner.w q).app ((smallEtalePullbackAb v).obj F)) := by
  have h₁ := SmoothBaseChange.isIso_higherBaseChangeMapAb_app_of_smooth b f₁ v f outer F
    tors q
  have rect := inner.paste_vert outer
  have h₂ := SmoothBaseChange.isIso_higherBaseChangeMapAb_app_of_smooth (i ≫ b) f₂ (u' ≫ v) f
    rect F tors q
  exact isIso_higherBaseChangeMapAb_app_of_paste_left f f₁ f₂ b i v u' outer.w inner.w q F
    h₂ (by infer_instance)

/-- On a spatial chart where a homogeneous spatial coordinate is one, the
universal incidence has equation `T + c + ∑ xᵢ Wᵢ = 0` over
the spatial coordinate ring. The leading variable `T` is a free dual coordinate. The constant term is the spatial coefficient of the normalized dual coordinate. -/
def incidenceIntercept {A : Type u} [CommRing A] {d : ℕ} (c : A) (x : Fin d → A) :
    MvPolynomial (Fin d) A := -MvPolynomial.C c - ∑ j, MvPolynomial.C (x j) * MvPolynomial.X j

/-- The affine intercept chart, as a closed immersion into the dual affine
space over `Spec A`. -/
def chartInclusion {A : Type u} [CommRing A] {d : ℕ} (c : A) (x : Fin d → A) :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (incidenceIntercept c x)))

instance {A : Type u} [CommRing A] {d : ℕ} (c : A) (x : Fin d → A) : IsClosedImmersion (chartInclusion c x) :=
  IsClosedImmersion.spec_of_surjective _
    (fun y => ⟨Polynomial.C y, Polynomial.eval_C⟩)

/-- Scheme-theoretic equation of the universal incidence on this spatial chart. -/
theorem chartInclusion_kernel {A : Type u} [CommRing A] {d : ℕ} (c : A) (x : Fin d → A) :
    RingHom.ker (Polynomial.evalRingHom (incidenceIntercept c x)) =
      Ideal.span {Polynomial.X - Polynomial.C (incidenceIntercept c x)} :=
  Polynomial.ker_evalRingHom _

/-- Projection from the ambient dual affine space to the spatial chart. -/
def chartProjection (A : Type u) [CommRing A] (d : ℕ) :=
  Spec.map (CommRingCat.ofHom
    ((Polynomial.C : MvPolynomial (Fin d) A →+* _).comp MvPolynomial.C))

private theorem smooth_mvProjection (A : Type u) [CommRing A] (d : ℕ) :
    Smooth (Spec.map (CommRingCat.ofHom (MvPolynomial.C : A →+* MvPolynomial (Fin d) A))) := by
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).2
  exact RingHom.smooth_algebraMap.mpr inferInstance

instance (A : Type u) [CommRing A] (d : ℕ) : Smooth (chartProjection A d) := by
  apply (HasRingHomProperty.Spec_iff (P := @Smooth)).2
  have : Algebra.Smooth (MvPolynomial (Fin d) A) (Polynomial (MvPolynomial (Fin d) A)) := ⟨inferInstance, inferInstance⟩
  apply RingHom.Smooth.comp
  · exact RingHom.smooth_algebraMap.mpr inferInstance
  · exact RingHom.smooth_algebraMap.mpr inferInstance

instance {A : Type u} [CommRing A] {d : ℕ} (c : A) (x : Fin d → A) :
    Smooth (chartInclusion c x ≫ chartProjection A d) := by
  unfold chartProjection chartInclusion
  rw [← Spec.map_comp]
  have h : CommRingCat.ofHom ((Polynomial.C : MvPolynomial (Fin d) A →+* _).comp MvPolynomial.C) ≫
      CommRingCat.ofHom (Polynomial.evalRingHom (incidenceIntercept c x)) =
      CommRingCat.ofHom (MvPolynomial.C : A →+* MvPolynomial (Fin d) A) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    change (Polynomial.C (MvPolynomial.C a)).eval (incidenceIntercept c x) = MvPolynomial.C a
    exact Polynomial.eval_C
  rw [h]
  exact smooth_mvProjection A d

/-- If spatial and dual points are normalized in the same coordinate, the
incidence equation forces the other spatial coordinates to generate the
unit ideal on the incidence. Thus the charts eliminating a free dual
coordinate cover this part of the universal incidence as well. -/
theorem incidencePivotCover {A : Type u} [CommRing A] {d : ℕ} (x y : Fin d → A)
    (inc : 1 + ∑ j, x j * y j = 0) :
    (⨆ j, PrimeSpectrum.basicOpen (x j)) = ⊤ := by
  apply PrimeSpectrum.iSup_basicOpen_eq_top_iff.mpr
  apply (Ideal.eq_top_iff_one _).mpr
  have h : ∑ j, x j * y j ∈ Ideal.span (Set.range x) :=
    Ideal.sum_mem _ fun j _ =>
      Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_range_self j))
  have e : (1 : A) = -(∑ j, x j * y j) := eq_neg_of_add_eq_zero_left inc
  rw [e]
  exact (Ideal.span (Set.range x)).neg_mem h

end DimensionGrowth.BettiIncidenceBaseChange
