/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.PhaseFamilies.WeilPhasePlaneChart
public import StacksFrontier.AlgebraicGeometry.C1573Port.SectionsToProjectiveSpace.StandardChart

/-! Equality and change of pivot of the actual projective-space chart
maps are controlled by their normalized homogeneous coordinates. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial HomogeneousLocalization
open Stacks.SectionsToProjectiveSpace Stacks.AlgebraicGeometry.ProjPolyChart
namespace DimensionGrowth.WeilDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local implicit_reducible] projectiveSpaceAtUniverse AffineSpace

variable {n : ℕ} {σ : Type} (i : Fin (n+1)) (e : σ ≃ {l : Fin (n+1) // l ≠ i})

/-- Homogeneous coordinates with the pivot set to one. -/
def normalizedProjectiveVector {B : Type} [One B] (v : σ → B) (l : Fin (n+1)) : B :=
  if h : l = i then 1 else v (e.symm ⟨l,h⟩)

private theorem chartRatioSection (l : Fin (n+1)) :
    (projectiveSpaceOver.chartIsoBasicOpen n i e).hom.appTop (C1573.chartRatio i l) =
      (Scheme.ΓSpecIso (.of (MvPolynomial σ (ULift ℤ)))).inv (normalizedProjectiveVector i e X l) := by
  by_cases h : l = i
  · subst l
    simp [C1573.chartRatio_self,normalizedProjectiveVector]
  let k := e.symm ⟨l,h⟩
  let T := coordRing.{0} n
  let G := coordGrading.{0} n
  let B := Away G (X i)
  let o := Proj.basicOpen G (X i)
  let E := Proj.basicOpenIsoSpec G (X i) (X_mem_one _ _ i) one_pos
  let H : CommRingCat.of B ⟶ _ := (Proj.basicOpenIsoAway G (X i) (X_mem_one _ _ i) one_pos).hom ≫ o.topIso.inv
  let γ := Scheme.ΓSpecIso (.of B)
  have c : γ.hom ≫ H = E.hom.appTop := by
    rw [Proj.basicOpenIsoSpec_hom]
    exact (Proj.basicOpenToSpec_app_top G (X i)).symm
  have c' : H ≫ E.inv.appTop = γ.inv := by
    apply (cancel_epi γ.hom).mp
    rw [← Category.assoc,c,← Scheme.Hom.comp_appTop,Iso.inv_hom_id,Iso.hom_inv_id]
    rfl
  let z := chartCoord (ULift ℤ) n i ⟨l,h⟩
  have eq : projectiveSpaceOver.chartRingHom n i e z = X k := by
    apply (projectiveSpaceOver.chartRingEquiv n i e).injective
    rw [show (projectiveSpaceOver.chartRingEquiv n i e) (projectiveSpaceOver.chartRingHom n i e z) = z from
      (projectiveSpaceOver.chartRingEquiv n i e).apply_symm_apply _]
    change z = chartEquiv _ n i (rename e (X k))
    simp only [rename_X,chartEquiv_apply,chartHom_X]
    exact congrArg (chartCoord (ULift ℤ) n i) (e.apply_symm_apply _).symm
  change ((Spec.map (CommRingCat.ofHom (projectiveSpaceOver.chartRingHom n i e))) ≫ E.inv).appTop (H z) = _
  rw [Scheme.Hom.comp_appTop]
  change (Spec.map (CommRingCat.ofHom (projectiveSpaceOver.chartRingHom n i e))).appTop ((H ≫ E.inv.appTop) z) = _
  rw [c']
  change (γ.inv ≫ (Spec.map (CommRingCat.ofHom (projectiveSpaceOver.chartRingHom n i e))).appTop) z = _
  rw [← Scheme.ΓSpecIso_inv_naturality,CommRingCat.comp_apply]
  change (Scheme.ΓSpecIso (.of (MvPolynomial σ (ULift ℤ)))).inv (projectiveSpaceOver.chartRingHom n i e z) = _
  rw [eq]
  simp [normalizedProjectiveVector,h,k]

theorem normalizedSpans {B : Type} [CommRing B] (v : σ → B) :
    Ideal.span (Set.range (normalizedProjectiveVector i e v)) = ⊤ :=
  Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i,rfl⟩) (by simp [normalizedProjectiveVector])

/-- Formula for a map into an integral standard chart on any test scheme. -/
theorem chartNormalizedCoordinates {Y : Scheme.{0}} (g : Y ⟶ Spec (.of (MvPolynomial σ (ULift ℤ)))) :
    let s := normalizedProjectiveVector i e (fun k ↦ g.appTop ((Scheme.ΓSpecIso _).inv (X k)))
    g ≫ projectiveSpaceOver.affineChartAtUniverse n i e = toProjectiveSpaceAtUniverse s (normalizedSpans i e _) := by
  intro s
  let b := (projectiveSpaceOver.chartIsoBasicOpen n i e).hom
  change g ≫ b ≫ (C1573.chartOpen i).ι = _
  rw [C1573.chartOpen_ι_eq,← Category.assoc]
  let t := C1573.chartRatio i
  have h (l : Fin (n+1)) : (g ≫ b).appTop (t l) = s l := by
    rw [Scheme.Hom.comp_appTop,CommRingCat.comp_apply,chartRatioSection]
    by_cases hl : l = i <;> simp [s,normalizedProjectiveVector,hl]
  have span := span_range_comp (g ≫ b).appTop.hom t (C1573.span_range_chartRatio i)
  rw [Stacks.ProjGlobalSectionsAppTop.hasPullbackNaturality (g ≫ b) t _ span]
  exact toProjectiveSpaceAtUniverse_congr (funext h) _ _

/-- Two maps into different standard charts agree in relative projective
space when their coordinate vectors differ by a unit and the base maps
agree. This holds on arbitrary test schemes, including scheme-theoretic
torus intersections before taking the closure. -/
theorem projectiveChangePivot {τ : Type} (j : Fin (n+1)) (e' : τ ≃ {l : Fin (n+1) // l ≠ j})
    {S Y : Scheme.{0}} (f : Y ⟶ AffineSpace σ S) (g : Y ⟶ AffineSpace τ S)
    (base : f ≫ (AffineSpace σ S ↘ S) = g ≫ (AffineSpace τ S ↘ S))
    (u : Γ(Y, ⊤)ˣ) (scale : ∀ l,
      normalizedProjectiveVector i e (fun k ↦ f.appTop (AffineSpace.coord S k)) l =
        (u : Γ(Y, ⊤)) * normalizedProjectiveVector j e' (fun k ↦ g.appTop (AffineSpace.coord S k)) l) :
    f ≫ projectiveSpaceOver.affineChart n i e S = g ≫ projectiveSpaceOver.affineChart n j e' S := by
  apply pullback.hom_ext
  · change (f ≫ projectiveSpaceOver.affineChart n i e S) ≫ (projectiveSpaceOver n S ↘ S) =
        (g ≫ projectiveSpaceOver.affineChart n j e' S) ≫ (projectiveSpaceOver n S ↘ S)
    simpa only [Category.assoc,projectiveSpaceOver.affineChart_over] using base
  · change (f ≫ projectiveSpaceOver.affineChart n i e S) ≫ projectiveSpaceOver.toIntegralAtUniverse n S =
        (g ≫ projectiveSpaceOver.affineChart n j e' S) ≫ projectiveSpaceOver.toIntegralAtUniverse n S
    rw [Category.assoc,Category.assoc,projectiveSpaceOver.affineChart_toIntegralAtUniverse,projectiveSpaceOver.affineChart_toIntegralAtUniverse,
      ← Category.assoc f,← Category.assoc g,chartNormalizedCoordinates,chartNormalizedCoordinates]
    let v := normalizedProjectiveVector j e' (fun k ↦ g.appTop (AffineSpace.coord S k))
    have hg := normalizedSpans j e' (fun k ↦ g.appTop (AffineSpace.coord S k))
    have hu : Ideal.span (Set.range fun l ↦ (u : Γ(Y,⊤)) * v l) = ⊤ := (span_range_unit_smul u v).trans hg
    apply (toProjectiveSpaceAtUniverse_congr (funext scale) _ hu).trans
    exact Stacks.ProjGlobalSectionsAppTop.hasUnitInvariance u v hg hu

end DimensionGrowth.WeilDeformation
