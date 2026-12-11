/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactDualEvaluation

/-! A compact excision map with uniformly annihilated kernel and cokernel
becomes invertible after the original inverse limit and a character which
inverts their annihilators. No exactness assumption on inverse limits enters. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
namespace DimensionGrowth.EndpointOrthogonality
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {R : Type} [CommRing R] {J : Type} [SmallCategory J]
    {F G : J ⥤ ModuleCat.{0} R} (u : F ⟶ G) (r s : R)
    (ker : ∀ i (x : F.obj i), u.app i x = 0 → r • x = 0)
    (coker : ∀ i (y : G.obj i), ∃ x : F.obj i, u.app i x = s • y)

include ker in
/-- A single scalar multiple of any lift is independent of the lift. -/
private theorem lift_unique (i : J) {x z : F.obj i} (eq : u.app i x = u.app i z) :
    r • x = r • z := by
  have h := ker i (x-z) (by rw [map_sub,eq,sub_self])
  rwa [smul_sub,sub_eq_zero] at h

include ker coker in
/-- Construct a natural reverse map whose two composites are multiplication
by the same scalar. The chosen lifts need not commute with transitions. -/
theorem compactExcision_scalarInverse :
    ∃ v : G ⟶ F, u ≫ v = (r*s) • 𝟙 F ∧ v ≫ u = (r*s) • 𝟙 G := by
  classical
  let l (i : J) (y : G.obj i) : F.obj i := (coker i y).choose
  have spec (i : J) (y : G.obj i) : u.app i (l i y) = s • y := (coker i y).choose_spec
  let v (i : J) : G.obj i ⟶ F.obj i := ModuleCat.ofHom {
    toFun := fun y ↦ r • l i y
    map_add' := fun x y ↦ by
      rw [← smul_add]
      apply lift_unique u r ker i
      rw [spec,map_add,spec,spec,smul_add]
    map_smul' := fun a y ↦ by
      change r • l i (a • y) = a • (r • l i y)
      rw [smul_comm a r]
      apply lift_unique u r ker i
      rw [spec,map_smul,spec,smul_comm a s] }
  let β : G ⟶ F := {
    app := v
    naturality := by
      intro i j m
      apply ModuleCat.hom_ext
      ext y
      change r • l j (G.map m y) = F.map m (r • l i y)
      rw [map_smul]
      apply lift_unique u r ker j
      calc
        u.app j (l j (G.map m y)) = s • G.map m y := spec j _
        _ = G.map m (s • y) := ((G.map m).hom.map_smul s y).symm
        _ = G.map m (u.app i (l i y)) := congrArg (G.map m) (spec i y).symm
        _ = u.app j (F.map m (l i y)) := ConcreteCategory.congr_hom (u.naturality m).symm _ }
  refine ⟨β,?_,?_⟩
  · ext i x
    change r • l i (u.app i x) = (r*s) • x
    rw [mul_smul]
    apply lift_unique u r ker i
    rw [spec,map_smul]
  · ext i y
    change u.app i (r • l i y) = (r*s) • y
    rw [map_smul,spec,mul_smul]

private theorem limit_scalar_id (D : J ⥤ ModuleCat.{0} R) (a : R) :
    lim.map (a • 𝟙 D) = a • 𝟙 (limit D) := by
  apply limit.hom_ext
  intro j
  change limMap (a • 𝟙 D) ≫ limit.π D j = _
  rw [limMap_π]
  apply ModuleCat.hom_ext
  ext x
  change a • limit.π D j x = limit.π D j (a • x)
  exact ((limit.π D j).hom.map_smul a x).symm

private theorem extend_scalar_id {L : Type} [Field L] (χ : R →+* L) (A : ModuleCat.{0} R) (a : R) :
    (ModuleCat.extendScalars.{0,0,0} χ).map (a • 𝟙 A) = χ a • 𝟙 _ := by
  let := χ.toAlgebra
  apply ModuleCat.ExtendScalars.hom_ext
  intro x
  change (1:L) ⊗ₜ[R] (a • x) = ((χ a)*(1:L)) ⊗ₜ[R] x
  exact (TensorProduct.smul_tmul (R := R) a (1:L) x).symm

include ker coker in
/-- Inverting the two uniform annihilators after taking the integral limit
already makes the original map an isomorphism. -/
theorem compactExcision_specializes {L : Type} [Field L] (χ : R →+* L) (hr : χ r ≠ 0) (hs : χ s ≠ 0) :
    IsIso ((ModuleCat.extendScalars.{0,0,0} χ).map (lim.map u)) := by
  obtain ⟨v,h₁,h₂⟩ := compactExcision_scalarInverse u r s ker coker
  let H := ModuleCat.extendScalars.{0,0,0} χ
  have h (D : J ⥤ ModuleCat.{0} R) : H.map (lim.map ((r*s) • 𝟙 D)) = χ (r*s) • 𝟙 _ := by
    rw [limit_scalar_id]; exact extend_scalar_id χ _ _
  have nz : χ (r*s) ≠ 0 := (map_mul χ r s).symm ▸ mul_ne_zero hr hs
  refine ⟨⟨(χ (r*s))⁻¹ • H.map (lim.map v),?_,?_⟩⟩
  · rw [Linear.comp_smul,← H.map_comp,← lim.map_comp,h₁,h,smul_smul,inv_mul_cancel₀ nz,one_smul]
  · rw [Linear.smul_comp,← H.map_comp,← lim.map_comp,h₂,h,smul_smul,inv_mul_cancel₀ nz,one_smul]

end DimensionGrowth.EndpointOrthogonality
