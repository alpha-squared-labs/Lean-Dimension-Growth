/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Normalization.FourierNormalizationCartesianChart
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Properties

/-! Descent on the source of a normalization and on its closed boundary
from the same pointed étale charts. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.Fourier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Closed chart equations globalize alongside the smoothness of the
ambient charts, provided they give the pullback of the marked ideal.
Their restrictions form an étale covering of the boundary. -/
theorem normalizationRelative_of_pointCharts {Y S : Scheme.{0}} (p : Y ⟶ S) (B : Y.IdealSheafData)
    (charts : ∀ y : Y, ∃ (T : Scheme.{0}) (q : T ⟶ Y) (_ : Etale q) (t : T) (_ : q t=y)
      (V : Scheme.{0}) (i : V ⟶ T) (_ : IsClosedImmersion i),
      B.comap q=i.ker ∧ Smooth (q ≫ p) ∧ Etale (i ≫ q ≫ p)) :
    Smooth p ∧ Etale (B.subschemeι ≫ p) := by
  choose T q hq t cover V i closed eq sm et using charts
  let U : Y.Cover Scheme.etalePrecoverage :=
    Scheme.Cover.mkOfCovers Y T q (fun y ↦ ⟨y,t y,cover y⟩) hq
  refine ⟨MorphismProperty.of_zeroHypercover_source (P:=@Smooth) U sm,?_⟩
  have ideal (y : Y) : B.subschemeι.ker ≤ (i y ≫ q y).ker := by
    rw [B.ker_subschemeι,Scheme.Hom.ker_comp,Scheme.IdealSheafData.le_map_iff_comap_le,eq]
  let v (y : Y) := IsClosedImmersion.lift B.subschemeι (i y ≫ q y) (ideal y)
  have fac (y : Y) : v y ≫ B.subschemeι=i y ≫ q y := IsClosedImmersion.lift_fac ..
  have sq (y : Y) : IsPullback (i y) (v y) (q y) B.subschemeι :=
    isPullback_of_isClosedImmersion _ _ _ _ (fac y).symm (by rw [B.ker_subschemeι,eq])
  have hv (y : Y) : Etale (v y) :=
    MorphismProperty.of_isPullback (P:=@Etale) (sq y) (hq y)
  have all (b : B.subscheme) : b ∈ Set.range (v (B.subschemeι b)) := by
    let y := B.subschemeι b
    obtain ⟨z,hz⟩ : b ∈ Set.range (pullback.snd (q y) B.subschemeι) := by
      rw [Scheme.Pullback.range_snd]
      exact ⟨t y,cover y⟩
    exact ⟨(sq y).isoPullback.inv z, by rw [←Scheme.Hom.comp_apply,(sq y).isoPullback_inv_snd,hz]⟩
  let W : B.subscheme.Cover Scheme.etalePrecoverage :=
    Scheme.Cover.mkOfCovers B.subscheme (fun b ↦ V (B.subschemeι b)) (fun b ↦ v (B.subschemeι b))
      (fun b ↦ ⟨b,all b⟩) (fun b ↦ hv (B.subschemeι b))
  apply MorphismProperty.of_zeroHypercover_source (P:=@Etale) W
  intro b
  change Etale (v (B.subschemeι b) ≫ B.subschemeι ≫ p)
  rw [←Category.assoc,fac,Category.assoc]
  exact et _

end DimensionGrowth.Fourier
