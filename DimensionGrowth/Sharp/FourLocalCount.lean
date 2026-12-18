/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.FourHeavyDisplacements
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.TernaryModels.TernaryQuotientCount
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.LinearPointHeights
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.FourHeavyCount
public import DimensionGrowth.Sharp.LocalDisplacements
import Mathlib.Tactic

/-! Exact endpoint. Adapted from FourHeavyCount. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpHeavy

theorem fourLayerCount (rect : Claim.rectangularCone) (K : Type) [Field K] [NumberField K]
    (H : ℝ) (hH : 1 ≤ H) :
    ∃ C > (0:ℝ), ∀ (G : Poly K 7) (w : Vec ℝ 7) (L : Vec K 9 →ₗ[K] Vec K 7)
      (σ : Equiv.Perm (Fin 7)) (X : Set (Vec K 9)) (R : ℝ),
      G.IsHomogeneous 3 → normalWeights G w → Function.Surjective L →
      (∀ i : Fin 4, 1/2 < w (σ (Fin.natAdd 3 i))) → 2 ≤ R → X ⊆ integralBox K 9 R →
      narrow (fourHeavyBaseMap L σ) X (R^(99/100:ℝ)) →
      planeHeight (LinearMap.ker (fourHeavyBaseMap L σ)) ≤ H*R^(99/100:ℝ) →
      CardBound {p ∈ X | sortedFibreIsKernel (m := 3) (h := 4) G (L '' X) (L p) σ ∧
        fourHeavyRegularDifference G (L '' X) (L p) σ} (C*R^(139/20:ℝ)) := by
  classical
  obtain ⟨D,hD,directions⟩ := fourLocal K
  obtain ⟨a,ha,bounds⟩ := subspaceBox_height_count K 9
  obtain ⟨b,hb,conic⟩ := ternaryQuotient_conicCount rect K 9 H (1/100) hH (by norm_num)
  let C := 4*a*b*(D^5*H+D^6)
  have dp := zero_lt_one.trans_le hD
  have ap := zero_lt_one.trans_le ha
  have hp := zero_lt_one.trans_le hH
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro G w L σ X R hom weights sur heavy hR box width height
  let r := R^(99/100:ℝ)
  let Z := fourHeavyBaseMap L σ
  let Q := (fourHeavyQuadrics G σ).comp (fourHeavyTopMap L σ)
  let J := planeHeight (LinearMap.ker Z)
  let Hs := {h ∈ translateSet (LinearMap.ker Z) 0 ∩ integralBox K 9 (D*r) | geoForm 2 (Q h)}
  let S := {p ∈ X | sortedFibreIsKernel (m := 3) (h := 4) G (L '' X) (L p) σ ∧ fourHeavyRegularDifference G (L '' X) (L p) σ}
  let Y (h : Vec K 9) := {y ∈ Z '' integralBox K 9 R | eval y (Q h) = 0}
  have onto := fourHeavyBaseMap_surjective sur σ
  have dim := Z.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  have ru : 1 ≤ R := by linarith
  have rp := zero_lt_one.trans_le ru
  have ur : 1 ≤ r := Real.one_le_rpow ru (by norm_num)
  have pr := zero_lt_one.trans_le ur
  have lt : r ≤ R := (Real.rpow_le_rpow_of_exponent_le ru (by norm_num : (99/100:ℝ) ≤ 1)).trans_eq (Real.rpow_one R)
  have jp : 0 < J := Height.mulHeight_pos _
  have num := (bounds (LinearMap.ker Z) 5 (by omega) 0 (D*r) (one_le_mul_of_one_le_of_one_le hD ur)).subset
    (S := Hs) (fun _ hx ↦ hx.1)
  have count := countTaggedFibres (m := 4) (S := S) Z Y num (show 0 ≤ b*R^(1+(1/100:ℝ))*J by positivity)
    (fun h hh ↦ conic Z onto R hR (height.trans (mul_le_mul_of_nonneg_left lt hp.le)) (Q h) hh.2) (by
      rintro ⟨_,p,hpS,rfl⟩
      obtain ⟨t,f,inj,fit⟩ := directions G w L σ X p r hom weights heavy ur width hpS.1 hpS.2.1 hpS.2.2
      refine ⟨t,f,inj,?_⟩
      intro x hx same
      obtain ⟨ker,inBox,reg,on⟩ := fit x hx.1 same
      exact ⟨⟨⟨by simpa only [translateSet,Set.mem_ofPred_eq,sub_zero,LinearMap.mem_ker] using ker,inBox⟩,reg⟩,
        ⟨⟨p,box hpS.1,rfl⟩,on⟩⟩)
  apply count.weaken
  change 4*(a*((D*r)^5+(D*r)^6/J)*(b*R^(1+(1/100:ℝ))*J)) ≤ C*R^(139/20:ℝ)
  have scale : r^6*R^(1+(1/100:ℝ)) = R^(139/20:ℝ) := by
    rw [show r = _ from rfl,←Real.rpow_mul_natCast rp.le,←Real.rpow_add rp]
    norm_num
  calc
    _ = 4*a*b*(D^5*r^5*J+D^6*r^6)*R^(1+(1/100:ℝ)) := by field_simp
    _ ≤ 4*a*b*(D^5*r^5*(H*r)+D^6*r^6)*R^(1+(1/100:ℝ)) := by
      have cap : J ≤ H*r := height
      gcongr
    _ = _ := by rw [←scale]; dsimp only [C]; ring

end DimensionGrowth.SharpHeavy
