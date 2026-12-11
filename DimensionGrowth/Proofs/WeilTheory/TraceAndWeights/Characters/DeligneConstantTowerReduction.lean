/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Characters.DeligneConstantLevelFunctions
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzAdicTraitFibre
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.PadicCoefficientTower

/-! Compatibility of the normalized arithmetic constant levels with reduction.
Both sides are compared at the universal rank-one generator over the final
étale object. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.SmallEtale
open Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
attribute [local instance] moduleCat_hasLimitsOfSize SmallEtale.hasWeakSheafify_over_moduleCat_ring
  SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
variable (B : BigEtaleSite.{0}) (X : B.Scheme) (ℓ : ℕ) [Fact ℓ.Prime]
local notation "U" => SmallEtale.final B X.obj X.property
local notation "R" n:arg => ZMod (ℓ^(n+1))
local notation "M" n:arg => ModuleCat.of (R n) (ULift.{1} (R n))
local notation "E" A:arg => sheafEquiv B X.obj X.property (ModuleCat.{1} A)
local notation "C" n:arg => ((E (R n)).inverse.obj (smallEtaleLocallyConstantMapsModuleSheaf.{0,0} (R n) X.obj (M n)))
local notation "J" => SmallEtale.topology B X.obj X.property
local notation "N" n:arg => boundedLevelFunctionsIso B X (R n)
local notation "ρ" n:arg => finiteLevelRingHom ℓ n
local notation "res" n:arg => restrictScalarsFunctor B X ℓ n

/-- Coefficient reduction of locally constant functions on each bounded
étale neighbourhood. -/
def boundedFunctionsReduction (n : ℕ) : C (n+1) ⟶ (res n).obj (C n) where
  hom := {
    app := fun V ↦ ModuleCat.ofHom (X := (C (n+1)).obj.obj V) (Y := ((res n).obj (C n)).obj.obj V) {
      toFun := fun t ↦ t.map (fun z : ULift.{1} (R (n+1)) ↦ (ULift.up ((ρ n) z.down) : ULift.{1} (R n)))
      map_add' := fun _ _ ↦ LocallyConstant.ext fun _ ↦ ULift.ext (map_add _ _ _)
      map_smul' := fun _ _ ↦ LocallyConstant.ext fun _ ↦ ULift.ext (map_mul _ _ _) }
    naturality := fun _ _ _ ↦ rfl }

omit [Fact ℓ.Prime] in
theorem boundedLevelFunctionsIso_reduction (n : ℕ) :
    (N (n+1)).hom ≫ boundedFunctionsReduction B X ℓ n =
      LAdicSheaf.shriekConstantTransition B X ℓ (U) n ≫ (res n).map (N n).hom := by
  apply (moduleShriekConstantSectionEquiv.{0,0,0} B X (R (n+1)) (U) _).injective
  rw [moduleShriekConstantSectionEquiv_apply,moduleShriekConstantSectionEquiv_apply]
  change ((boundedFunctionsReduction B X ℓ n).hom.app (op (U))).hom
      (((N (n+1)).hom.hom.app (op (U))).hom _) =
    ((N n).hom.hom.app (op (U))).hom (((LAdicSheaf.shriekConstantTransition B X ℓ (U) n).hom.app (op (U))).hom _)
  rw [boundedLevelFunctionsIso_generator,LAdicSheaf.shriekConstantTransition_generator,
    boundedLevelFunctionsIso_generator]
  exact LocallyConstant.ext fun _ ↦ ULift.ext (map_one (ρ n))

open EtaleSpecialization
local notation "Λ" => ℤ_[ℓ]
local notation "O" n:arg => (coefficientTower ℓ).obj (op n)
local notation "Q" => coefficientTower ℓ ⋙ ModuleCat.uliftFunctor.{1,0} (Λ)
local notation "r" n:arg => PadicInt.toZModPow (p := ℓ) (n+1)
local notation "V" n:arg => (ModuleCat.restrictScalars.{1} (r n)).obj (M n)

/-- The specified quotient of the valuation ring with its original scalar
action is the finite residue module, including its universe lift. -/
def coefficientValuesIso (n : ℕ) : (Q).obj (op n) ≅ (V n) := by
  let e := coefficientTowerResidue ℓ n
  let t : (Q).obj (op n) ≃ₗ[Λ] (V n) := {
    toFun := fun x ↦ ULift.up (e x.down)
    invFun := fun x ↦ ULift.up (e.symm x.down)
    left_inv := fun x ↦ ULift.ext (e.symm_apply_apply x.down)
    right_inv := fun x ↦ ULift.ext (e.apply_symm_apply x.down)
    map_add' := fun x y ↦ ULift.ext (e.map_add x.down y.down)
    map_smul' := by
      intro c x
      obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (I := (Ideal.span ({(ℓ : Λ)} : Set (Λ)))^(n+1)) x.down
      apply ULift.ext
      change e (c • x.down) = (r n) c * e x.down
      rw [← ha]
      change coefficientTowerResidue ℓ n (Ideal.Quotient.mk _ (c*a)) =
        (r n) c * coefficientTowerResidue ℓ n (Ideal.Quotient.mk _ a)
      rw [coefficientTowerResidue_mk,coefficientTowerResidue_mk,map_mul] }
  exact t.toModuleIso

theorem coefficientValuesIso_reduction (n : ℕ) (x : (Q).obj (op (n+1))) :
    (((coefficientValuesIso ℓ n).hom.hom (((Q).map (homOfLE (Nat.le_succ n)).op).hom x)) : ULift.{1} (R n)).down =
      (ρ n) (((coefficientValuesIso ℓ (n+1)).hom.hom x) : ULift.{1} (R (n+1))).down :=
  coefficientTowerResidue_transition ℓ n x.down

end DimensionGrowth.Deligne
