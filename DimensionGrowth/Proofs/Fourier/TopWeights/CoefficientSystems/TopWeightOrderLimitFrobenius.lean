/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.CoefficientSystems.DeligneArithmeticOrderLimit
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleFrobeniusCoefficients
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiOrderSheafComparison

/-! The original character on a compact group-ring tower factors through
the character order even on the induced endomorphism of its inverse limit.
Restriction from the quotient and splitting its projector both retain that
endomorphism. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits ModuleCat
open scoped TensorProduct ChangeOfRings
namespace DimensionGrowth.Deligne
open Stacks.EtaleCohomology EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients BettiPhaseGraph
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] moduleCat_hasLimitsOfSize

variable {R S L : Type} [CommRing R] [CommRing S] [CommRing L] (p : R →+* S) (h : S →+* L)
local notation "res" => ModuleCat.restrictScalars.{1} p
local notation "ext" f:arg => ModuleCat.extendScalars.{0,0,1} f
local notation "change" f:arg => (Functor.whiskeringRight ℕᵒᵖ _ _).obj (f)
local notation "special" f:arg => (lim : (ℕᵒᵖ ⥤ _) ⥤ _) ⋙ ext f

/-- If a quotient tower is first read as a tower over the original ring,
specializing its inverse limit gives the same functor on all interlevel maps. -/
def restrictOrderLimitIso (sur : Function.Surjective p) :
    (change (res)) ⋙ (special (h.comp p)) ≅ special h := by
  have full : (res).Full := {
    map_surjective := fun {M N} u ↦ by
      let v : M →ₗ[S] N := {
        toFun := u
        map_add' := u.hom.map_add
        map_smul' := fun c x ↦ by
          obtain ⟨y,rfl⟩ := sur c
          exact u.hom.map_smul y x }
      exact ⟨ModuleCat.ofHom v,rfl⟩ }
  let counit := asIso (extendRestrictScalarsAdj.{1,0,0} p).counit
  let coeff : (res) ⋙ (ext (h.comp p)) ≅ (ext h) :=
    Functor.isoWhiskerLeft (res) (extendScalarsComp p h) ≪≫
      Functor.isoWhiskerRight counit (ext h) ≪≫ Functor.leftUnitor _
  exact Functor.isoWhiskerRight (preservesLimitNatIso (J:=ℕᵒᵖ) (res)).symm (ext (h.comp p)) ≪≫
    Functor.isoWhiskerLeft lim coeff

variable (q : R →+* L)

/-- A scalar projector which evaluates to one on the character acts
as the identity after specialization of the entire tower. -/
theorem specializeTower_scalarIdentity {D : ℕᵒᵖ ⥤ ModuleCat.{1} R} (t : D ⟶ D)
    (b : R) (one : q b = 1) (proj : ∀ j, t.app j = b • 𝟙 (D.obj j)) :
    (special q).map t = 𝟙 _ := by
  have eq : lim.map t = b • 𝟙 (limit D) := by
    apply limit.hom_ext
    intro j
    change limMap t ≫ limit.π D j = _
    rw [limMap_π,proj]
    ext x
    exact ((limit.π D j).hom.map_smul b x).symm
  change (ext q).map (lim.map t) = _
  rw [eq]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => exact (map_add _ x y).trans (congrArg₂ (·+·) hx hy)
  | tmul a m =>
    change a ⊗ₜ[R] (b • m) = a ⊗ₜ[R] m
    have fixed : b • a = a := by
      rw [ModuleCat.restrictScalars.smul_def,one,one_smul]
    rw [← TensorProduct.smul_tmul,fixed]

/-- Specialization identifies the selected summand with the original
tower when the character sends its defining idempotent to one. -/
def specializeTowerRetractIso {D W : ℕᵒᵖ ⥤ ModuleCat.{1} R} (s : Retract D W)
    (b : R) (one : q b = 1) (proj : ∀ j, s.r.app j ≫ s.i.app j = b • 𝟙 (W.obj j)) :
    (special q).obj D ≅ (special q).obj W where
  hom := (special q).map s.i
  inv := (special q).map s.r
  hom_inv_id := by rw [← Functor.map_comp,s.retract]; exact (special q).map_id _
  inv_hom_id := by rw [← Functor.map_comp]; exact specializeTower_scalarIdentity q _ b one proj

theorem specializeTowerRetractIso_intertwines {D W : ℕᵒᵖ ⥤ ModuleCat.{1} R} (s : Retract D W)
    (b : R) (one : q b = 1) (proj : ∀ j, s.r.app j ≫ s.i.app j = b • 𝟙 (W.obj j))
    (u : D ⟶ D) (v : W ⟶ W) (comm : u ≫ s.i = s.i ≫ v) :
    (special q).map u ≫ (specializeTowerRetractIso q s b one proj).hom =
      (specializeTowerRetractIso q s b one proj).hom ≫ (special q).map v :=
  ((special q).map_comp _ _).symm.trans
    (((special q).congr_map comm).trans ((special q).map_comp _ _))

end DimensionGrowth.Deligne
