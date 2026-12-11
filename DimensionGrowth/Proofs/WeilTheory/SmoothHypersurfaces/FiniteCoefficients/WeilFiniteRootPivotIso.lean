/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.FiniteCoefficients.WeilFiniteRootModel

/-! The quotient hypersurface, restricted over the good parameter open,
is the actual pivot chart of the modified compactification. The chart
identifies the projection and the distinguished interior open. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.WeilDeformation
set_option quotPrecheck false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem intersectOpenCharts {X Y T : Scheme} (x : X ⟶ T) (y : Y ⟶ T) [IsOpenImmersion x] [IsOpenImmersion y]
    (V : X.Opens) (W : Y.Opens) (hv : x ⁻¹ᵁ y.opensRange = V) (hw : y ⁻¹ᵁ x.opensRange = W) :
    ∃ e : V.toScheme ≅ W.toScheme, e.hom ≫ W.ι ≫ y = V.ι ≫ x := by
  subst V W
  let u := (x ⁻¹ᵁ y.opensRange).ι ≫ x
  let v := (y ⁻¹ᵁ x.opensRange).ι ≫ y
  have h : u.opensRange = v.opensRange := by
    simp only [u,v,Scheme.Hom.opensRange_comp,Scheme.Opens.opensRange_ι,Scheme.Hom.image_preimage_eq_opensRange_inf]
    exact inf_comm ..
  let e := IsOpenImmersion.isoOfRangeEq u v (congrArg SetLike.coe h)
  exact ⟨e,IsOpenImmersion.isoOfRangeEq_hom_fac ..⟩

variable (k : Type) [Field k] [Fintype k] (m b : ℕ) (a : Fin (m+1))
local notation "R₀" => CoeffRing k (m+1) (b+1)
local notation "S₀" => Spec (.of (R₀))
local notation "P₀" => projectiveSpaceOver (m+1) (S₀)
local notation "B₀" => projectiveSpaceOver 1 (P₀)
local notation "A₀" => Poly (R₀) (m+2)
local notation "F₀" => universalPhase k (m+1) (b+1)
local notation "N₀" => Fintype.card k
local notation "I₀" => Ideal.span {finiteRootEquation a (F₀) (b+1) ((N₀)-1)}
local notation "C₀" => modifiedCoverCompactification (R₀) (m+1) (b+1) (N₀) (Stacks.ArtinSchreier.poly k (F₀))
local notation "i₀" => modifiedCoverImmersion (R₀) (m+1) (b+1) (N₀) (Stacks.ArtinSchreier.poly k (F₀))
local notation "p₀" => (phaseModifiedAmbient (R₀) (m+1) (b+1) (N₀)).hom
local notation "M₀" => universalModifiedCompactification k m b
local notation "G₀" => parameterOpen k m b
local notation "u₀" => finiteRootModifiedSpatialChart (R₀) m a (b+1) (N₀)
local notation "U₀" => universalBoundaryPivot k m b a 0
local notation "z₀" => (X (Fin.succ (0:Fin (m+1))) : A₀)
local notation "v₀" => finiteRootSpatialChart (R₀) m a
local notation "D₀" => Spec.algebraMap (R₀) ((A₀) ⧸ (I₀))

theorem finiteRootPivotIso :
    let V := (D₀) ⁻¹ᵁ (G₀)
    ∃ e : V.toScheme ≅ (U₀).toScheme,
      (e.hom ≫ (U₀).ι ≫ (M₀).toBase ≫ (G₀).ι = V.ι ≫ (D₀)) ∧
      (e.hom ≫ (U₀).ι) ⁻¹ᵁ (M₀).immersion.opensRange = V.ι ⁻¹ᵁ PrimeSpectrum.basicOpen ((Ideal.Quotient.mk (I₀)) (z₀)) := by
  intro V
  let π := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I₀)))
  let l := pullback.fst (C₀).toBase (G₀).ι
  obtain ⟨t,ht,sq⟩ := finiteRootUniversalCompactificationChart (k:=k) m b a
  have tbase : t ≫ (C₀).toBase = D₀ := by
    change t ≫ (i₀).imageι ≫ (p₀) ≫ ((B₀) ↘ (P₀)) ≫ ((P₀) ↘ (S₀)) = _
    rw [← Category.assoc t,←sq.w,Category.assoc,←Category.assoc (u₀) (p₀),
      finiteRootModifiedSpatialChart_over (R₀) m a (b+1) (N₀),finiteRootSpatialChart_toBase]
    rw [← Spec.map_comp]
    rfl
  have tr : t.opensRange = (i₀).imageι ⁻¹ᵁ (u₀).opensRange := by
    have h : (sq.isoPullback.hom ≫ pullback.snd (u₀) (i₀).imageι).opensRange = (i₀).imageι ⁻¹ᵁ (u₀).opensRange := by
      rw [Scheme.Hom.opensRange_comp_of_isIso,Scheme.Hom.opensRange_pullbackSnd]
    simpa only [sq.isoPullback_hom_snd] using h
  have lv : t ⁻¹ᵁ l.opensRange = V := by
    rw [show l.opensRange = (C₀).toBase ⁻¹ᵁ (G₀) from by rw [Scheme.Hom.opensRange_pullbackFst,Scheme.Opens.opensRange_ι],
      ←Scheme.Hom.comp_preimage,tbase]
  have rv : l ⁻¹ᵁ t.opensRange = U₀ := by
    rw [tr,finiteRootModifiedSpatialChart_range]
    rfl
  obtain ⟨e,same⟩ : ∃ e : V.toScheme ≅ (U₀).toScheme, e.hom ≫ (U₀).ι ≫ l = V.ι ≫ t := by
    exact intersectOpenCharts t l V (U₀) lv rv
  have base : (M₀).toBase ≫ (G₀).ι = l ≫ (C₀).toBase := pullback.condition.symm
  refine ⟨e, ?_, ?_⟩
  · rw [base,←Category.assoc (U₀).ι,←Category.assoc e.hom,same,Category.assoc,tbase]
  · rw [universalModifiedInterior_spatialChart,← Scheme.Hom.comp_preimage]
    have eq : (e.hom ≫ (U₀).ι) ≫ universalModifiedSpatialProjection k m b =
        V.ι ≫ π ≫ (v₀) ≫ ((B₀) ↘ (P₀)) := by
      change _ ≫ l ≫ (i₀).imageι ≫ (p₀) ≫ ((B₀) ↘ (P₀)) = _
      rw [Category.assoc,←Category.assoc (U₀).ι,←Category.assoc e.hom,same,Category.assoc,←Category.assoc t,←sq.w,
        Category.assoc,←Category.assoc (u₀) (p₀),finiteRootModifiedSpatialChart_over (R₀) m a (b+1) (N₀)]
    rw [eq,Scheme.Hom.comp_preimage]
    have inside (x : Spec (.of (A₀))) : (v₀) x ∈ projectiveSpaceOver.standardChart 1 (P₀) 0 := by
      obtain ⟨v,hv⟩ := finiteRootSpatialChart_in_rootOpen (R₀) m a ⟨x,rfl⟩
      exact hv ▸ v.property
    have h : ((v₀) ≫ ((B₀) ↘ (P₀))) ⁻¹ᵁ projectiveSpaceOver.standardChart (m+1) (S₀) 0 = PrimeSpectrum.basicOpen (z₀) := by
      rw [← finiteRootSpatialChart_range (R₀) m a,biprojectiveChart_range]
      ext x
      exact (and_iff_right (inside x)).symm
    rw [Scheme.Hom.comp_preimage,h,SpecMap_preimage_basicOpen]
    rfl

end DimensionGrowth.WeilDeformation
