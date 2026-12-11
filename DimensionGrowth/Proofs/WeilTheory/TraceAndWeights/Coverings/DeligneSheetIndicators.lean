/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.FiniteEtale.EtaleCoverMatrixUnits
public import Mathlib.Topology.LocallyConstant.Algebra

/-! Graph indicators compare permutation coefficients with functions on finite étale covers. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth.Deligne
open EtaleCompactSections
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S : Scheme.{0}} {T U V : S.Etale} (a : U ⟶ V)

theorem sheetGraph_preimage (h : T ⟶ U) :
    (prod.map h (𝟙 V)).left ⁻¹' Set.range (prod.lift (𝟙 U) a).left =
      Set.range (prod.lift (𝟙 T) (h ≫ a)).left := by
  ext z
  let p := geometricPoint z ≫ (T ⨯ V).hom
  let pt := Scheme.pointSmallEtale p
  let w : pt.fiber.obj (T ⨯ V) := Over.homMk (geometricPoint z) rfl
  let b := prod.map h (𝟙 V)
  have e₁ := coverGraph_geometricPoint p a (pt.fiber.map b w)
  have e₂ := coverGraph_geometricPoint p (h ≫ a) w
  let ξ := (default : Spec (.of (SeparableClosure ((T ⨯ V).left.residueField z))))
  have mem₁ : (pt.fiber.map b w).left ξ = b.left z := by
    change b.left (geometricPoint z ξ) = _
    rw [geometricPoint_image]
  have mem₂ : w.left ξ = z := geometricPoint_image z
  rw [mem₁] at e₁
  rw [mem₂] at e₂
  change b.left z ∈ Set.range (prod.lift (𝟙 U) a).left ↔ z ∈ Set.range (prod.lift (𝟙 T) (h ≫ a)).left
  rw [e₁,e₂]
  dsimp only [pt]
  simp only [b,← Functor.map_comp_apply,prod.map_snd,prod.map_fst_assoc,Category.comp_id,Category.assoc]

/-- Inverse pullback by a deck transformation sends the indicator of a
sheet to the indicator of its image. -/
theorem sheetGraph_deck {W : S.Etale} (d : V ≅ W) :
    (prod.map (𝟙 U) d.inv).left ⁻¹' Set.range (prod.lift (𝟙 U) a).left =
      Set.range (prod.lift (𝟙 U) (a ≫ d.hom)).left := by
  let v := prod.map (𝟙 U) d.inv
  let u := prod.map (𝟙 U) d.hom
  have uv : v ≫ u = 𝟙 _ := by
    apply prod.hom_ext <;> simp [v,u]
  have f : prod.lift (𝟙 U) a ≫ u = prod.lift (𝟙 U) (a ≫ d.hom) := by
    apply prod.hom_ext <;> simp [u]
  have g : prod.lift (𝟙 U) (a ≫ d.hom) ≫ v = prod.lift (𝟙 U) a := by
    apply prod.hom_ext <;> simp [v]
  ext z
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨x,?_⟩
    rw [← f]
    exact (congrArg u.left hx).trans (congrArg (fun q : U ⨯ W ⟶ U ⨯ W ↦ q.left z) uv)
  · rintro ⟨x,rfl⟩
    exact ⟨x,(congrArg (fun q : U ⟶ U ⨯ V ↦ q.left x) g).symm⟩

variable {R : Type} [CommRing R] (M : ModuleCat.{0} R) [IsFinite V.hom]

/-- Insert a coefficient as a locally constant function supported on the graph
of the chosen sheet of the finite étale cover. -/
def sheetIndicator : M →ₗ[R] LocallyConstant (U ⨯ V).left M where
  toFun m := (LocallyConstant.const _ m).indicator (coverGraph_isClopen U V a)
  map_add' x y := by
    classical
    ext z
    by_cases h : z ∈ Set.range (prod.lift (𝟙 U) a).left <;>
      simp [h]
  map_smul' c x := by
    classical
    ext z
    by_cases h : z ∈ Set.range (prod.lift (𝟙 U) a).left <;>
      simp [h]

theorem sheetIndicator_restrict (h : T ⟶ U) (m : M) (z : (T ⨯ V).left) :
    sheetIndicator a M m ((prod.map h (𝟙 V)).left z) = sheetIndicator (h ≫ a) M m z := by
  classical
  have e := Set.ext_iff.mp (sheetGraph_preimage a h) z
  change ((prod.map h (𝟙 V)).left z ∈ Set.range (prod.lift (𝟙 U) a).left ↔
    z ∈ Set.range (prod.lift (𝟙 T) (h ≫ a)).left) at e
  simp only [sheetIndicator,LinearMap.coe_mk,AddHom.coe_mk,LocallyConstant.indicator_apply_eq_if,
    e]
  rfl

theorem sheetIndicator_changeValues {N : ModuleCat.{0} R} (u : M ⟶ N) (m : M) (z : (U ⨯ V).left) :
    u (sheetIndicator a M m z) = sheetIndicator a N (u m) z := by
  classical
  by_cases h : z ∈ Set.range (prod.lift (𝟙 U) a).left <;>
    simp [sheetIndicator,h]

theorem sheetIndicator_deck {W : S.Etale} [IsFinite W.hom] (d : V ≅ W) (m : M) (z : (U ⨯ W).left) :
    sheetIndicator a M m ((prod.map (𝟙 U) d.inv).left z) = sheetIndicator (a ≫ d.hom) M m z := by
  classical
  have e := Set.ext_iff.mp (sheetGraph_deck a d) z
  change ((prod.map (𝟙 U) d.inv).left z ∈ Set.range (prod.lift (𝟙 U) a).left ↔
    z ∈ Set.range (prod.lift (𝟙 U) (a ≫ d.hom)).left) at e
  simp only [sheetIndicator,LinearMap.coe_mk,AddHom.coe_mk,LocallyConstant.indicator_apply_eq_if,e]
  rfl

/-- The coefficient-valued module of finite formal sums of sheets maps
linearly to the functions on the base-changed cover. -/
def sheetFunctions (U V : S.Etale) [IsFinite V.hom] :
    ((shrinkYoneda.{0}.obj V).obj (.op U) →₀ M) →ₗ[R] LocallyConstant (U ⨯ V).left M :=
  Finsupp.lsum R (fun j ↦ sheetIndicator (shrinkYonedaObjObjEquiv j) M)

theorem sheetFunctions_single (j : (shrinkYoneda.{0}.obj V).obj (.op U)) (m : M) :
    sheetFunctions M U V (Finsupp.single j m) = sheetIndicator (shrinkYonedaObjObjEquiv j) M m :=
  Finsupp.lsum_single R _ j m

end DimensionGrowth.Deligne
