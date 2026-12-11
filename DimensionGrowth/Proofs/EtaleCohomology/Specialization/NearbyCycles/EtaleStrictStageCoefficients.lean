/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleStrictSliceSections

/-! The comparison map on a chosen étale stage, transposed to the inverse-image sheaves. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleField
open EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {R : Type} [CommRing R] {Y X : Scheme.{0}} (s : Y ⟶ X) (T : X.Etale)
    (q : Y ⟶ T.left) (w : q ≫ T.hom = s) (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R))
local notation "M" => ModuleCat.{0} R
local notation "P" => ((stageSite T).sheafPushforwardContinuous M T.left.smallEtaleTopology X.smallEtaleTopology).obj F
local notation "G" => (arithmeticPullback s M).obj F
local notation "L" => (arithmeticPullback q M).obj (P)
local notation "B" => etaleBaseChange s
local notation "Q" => etaleBaseChange q
local notation "adj" => (Q).sheafAdjunctionContinuous M T.left.smallEtaleTopology Y.smallEtaleTopology
local notation "μ" => stageSectionMap s T q F w

/-- The adjoint of the actual map from stage sections to the original inverse image. -/
def stageSectionTranspose : (L) ⟶ (G) := ((adj).homEquiv (P) (G)).symm (μ)
local notation "τ" => stageSectionTranspose s T q w F

theorem stageSectionTranspose_restrict {W : Y.Etale} (N : T.left.Etale) (k : W ⟶ (Q).obj N) :
    chartSection q (P) k ≫ (τ).hom.app (op W) = chartSection s F (k ≫ stageChartMap s T q w N) := by
  let t := τ
  have h : (adj).homEquiv _ _ t = μ := Equiv.apply_symm_apply _ _
  rw [Adjunction.homEquiv_unit] at h
  have e := congrArg (fun f ↦ ((sheafToPresheaf T.left.smallEtaleTopology M).map f).app (op N)) h
  change ((adj).unit.app (P)).hom.app (op N) ≫ t.hom.app (op ((Q).obj N)) = chartSection s F (stageChartMap s T q w N) at e
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (t.hom.naturality k.op)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans (chartSection_comp_chart s F _ k))))

theorem stageSectionTranspose_injective (V : Y.Etale) : Function.Injective ((τ).hom.app (op V)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z h
  have zero : (L).obj.map (𝟙 V).op z = 0 := by
    apply section_map_zero_of_range_subset
    intro y
    obtain ⟨W,_,l,hit,N,_,k,a,eq⟩ := chartSection_locally_surjective q (P) V z y
    refine ⟨W,l,hit,?_⟩
    rw [eq]
    apply (stageSectionChart_zero_iff s T q w F N k a).mp
    have et := ConcreteCategory.congr_hom (stageSectionTranspose_restrict s T q w F N k) a
    change (τ).hom.app _ (chartSection q (P) k a) = _ at et
    rw [← eq,(τ).hom.naturality_apply l.op,h,map_zero] at et
    exact et.symm
  simpa using zero

theorem stageSectionTranspose_epi : Epi (τ) := by
  apply (Sheaf.isLocallySurjective_iff_epi' (φ := τ)).mp
  constructor
  intro V z
  apply (covering_iff _).mpr
  intro y
  obtain ⟨W,_,l,⟨v,hit⟩,U,_,k,a,eq⟩ := chartSection_locally_surjective s F V z y
  let N := (etaleBaseChange T.hom).obj U
  let e := modelChartIso s T q w U
  let k' := k ≫ e.inv
  let u := stageCounit T U
  let x := chartSection q (P) k' (F.obj.map u.op a)
  refine ⟨W,l,v,⟨x,?_⟩,hit⟩
  have e₁ := ConcreteCategory.congr_hom (stageSectionTranspose_restrict s T q w F N k') (F.obj.map u.op a)
  have e₂ := ConcreteCategory.congr_hom (chartSection_comp_original s F (k' ≫ stageChartMap s T q w N) u) a
  have comp : (k' ≫ stageChartMap s T q w N) ≫ (B).map u = k := by
    change ((k ≫ e.inv) ≫ _) ≫ _ = _
    rw [Category.assoc,Category.assoc]
    change k ≫ e.inv ≫ e.hom = k
    simp
  exact e₁.trans (e₂.trans ((congrArg (fun v ↦ chartSection s F v a) comp).trans eq.symm))

/-- After taking the adjoint the comparison on an arbitrary étale stage
is the coefficient isomorphism on the source of the pullback. -/
theorem stageSectionTranspose_isIso : IsIso (τ) := by
  have : Mono ((sheafToPresheaf _ M).map (τ)) := (NatTrans.mono_iff_mono_app _).2
    (fun V ↦ (ModuleCat.mono_iff_injective _).2 (stageSectionTranspose_injective s T q w F V.unop))
  have : Mono (τ) := (sheafToPresheaf _ M).mono_of_mono_map inferInstance
  have := stageSectionTranspose_epi s T q w F
  exact isIso_of_mono_of_epi _
end DimensionGrowth.EtaleField
