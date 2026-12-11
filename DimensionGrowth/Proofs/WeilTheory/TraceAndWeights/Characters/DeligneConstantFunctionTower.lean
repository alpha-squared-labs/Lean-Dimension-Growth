/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.Characters.DeligneConstantTowerReduction

/-! The constant arithmetic adic sheaf and the original system of locally
constant coefficient functions are identified before taking cohomology. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.SmallEtale
open Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
attribute [local instance] moduleCat_hasLimitsOfSize SmallEtale.hasWeakSheafify_over_moduleCat_ring
  SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring
variable (ℓ : ℕ) [Fact ℓ.Prime]
local notation "Λ" => ℤ_[ℓ]
local notation "R" n:arg => ZMod (ℓ^(n+1))
local notation "M" n:arg => ModuleCat.of (R n) (ULift.{1} (R n))
local notation "r" n:arg => PadicInt.toZModPow (p := ℓ) (n+1)
local notation "V" n:arg => (ModuleCat.restrictScalars.{1} (r n)).obj (M n)
local notation "Q" => EtaleSpecialization.coefficientTower ℓ ⋙ ModuleCat.uliftFunctor.{1,0} (Λ)

def residueValueReduction (n : ℕ) : V (n+1) ⟶ V n :=
  ModuleCat.ofHom (X := V (n+1)) (Y := V n) {
    toFun := fun x ↦ ULift.up (finiteLevelRingHom ℓ n x.down)
    map_add' := fun _ _ ↦ ULift.ext (map_add _ _ _)
    map_smul' := fun c x ↦ ULift.ext (by
      change finiteLevelRingHom ℓ n ((r (n+1)) c * x.down) = (r n) c * _
      rw [map_mul,DFunLike.congr_fun (toZModPow_succ_comp ℓ n) c]
      rfl) }

def residueValueTower := Functor.ofOpSequence (X := fun n ↦ V n) (residueValueReduction ℓ)
local notation "T" => residueValueTower ℓ
local notation "δ" n:arg => (homOfLE (Nat.le_succ n)).op

def quotientResidueTowerIso : (Q) ≅ (T) := by
  let η : (Q) ⟶ (T) := NatTrans.ofOpSequence (fun n ↦ (coefficientValuesIso ℓ n).hom) fun n ↦ by
    rw [show (T).map (δ n) = residueValueReduction ℓ n from Functor.ofOpSequence_map_homOfLE_succ _ n]
    exact ModuleCat.hom_ext (LinearMap.ext (fun x ↦ ULift.ext (coefficientValuesIso_reduction ℓ n x)))
  letI (a : ℕᵒᵖ) : IsIso (η.app a) := inferInstanceAs (IsIso (coefficientValuesIso ℓ a.unop).hom)
  letI := NatIso.isIso_of_isIso_app η
  exact asIso η

variable (B : BigEtaleSite.{0}) (X : B.Scheme) [hX : IsNoetherian X.obj]
local instance : QuasiSeparatedSpace X.obj := @IsLocallyNoetherian.quasiSeparatedSpace X.obj hX.toIsLocallyNoetherian
local notation "E" => sheafEquiv B X.obj X.property (ModuleCat.{1} (Λ))
local notation "J" => SmallEtale.topology B X.obj X.property
local notation "C" => locallyConstantCoefficient (Λ) X.obj
local notation "L" => LAdicSheaf.constantSystem B X ℓ
local notation "P" n:arg => LAdicSheaf.padicLevel B X ℓ (L) n

def boundedPadicResidueIso (n : ℕ) : (P n) ≅ (E).inverse.obj ((C).obj (V n)) :=
  (sheafCompose (J) (ModuleCat.restrictScalars.{1} (r n))).mapIso (boundedLevelFunctionsIso B X (R n))

theorem boundedPadicResidueIso_reduction (n : ℕ) :
    LAdicSheaf.padicTransition B X ℓ (L) n ≫ (boundedPadicResidueIso ℓ B X n).hom =
      (boundedPadicResidueIso ℓ B X (n+1)).hom ≫ (E).inverse.map ((C).map (residueValueReduction ℓ n)) := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext W
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (congrArg (fun f ↦ (f.hom.app W).hom x) (boundedLevelFunctionsIso_reduction B X ℓ n)).symm

private theorem map_square_counit {A B : Type*} [Category* A] [Category* B] (e : A ≌ B)
    {U₁ U₂ : A} {Z₁ Z₂ : B} (u : U₁ ⟶ U₂) (v : Z₁ ⟶ Z₂) (a : U₁ ⟶ e.inverse.obj Z₁) (b : U₂ ⟶ e.inverse.obj Z₂)
    (eq : u ≫ b = a ≫ e.inverse.map v) :
    e.functor.map u ≫ e.functor.map b ≫ (e.counitIso.app Z₂).hom =
      (e.functor.map a ≫ (e.counitIso.app Z₁).hom) ≫ v := by
  have nat : e.functor.map (e.inverse.map v) ≫ (e.counitIso.app Z₂).hom = (e.counitIso.app Z₁).hom ≫ v :=
    e.counitIso.hom.naturality v
  rw [← Category.assoc,← Functor.map_comp,eq,Functor.map_comp,Category.assoc,nat,Category.assoc]

/-- The normalized isomorphisms commute with all transition maps on the
ordinary small étale site, for the original quotients of the valuation ring. -/
def constantPadicFunctionTowerIso : LAdicSheaf.padicTower B X ℓ (L) ≅ (Q) ⋙ (C) := by
  let η (n : ℕ) := (E).functor.mapIso (boundedPadicResidueIso ℓ B X n) ≪≫ (E).counitIso.app ((C).obj (V n))
  let t : LAdicSheaf.padicTower B X ℓ (L) ⟶ (T) ⋙ (C) :=
    NatTrans.ofOpSequence (fun n ↦ (η n).hom) fun n ↦ by
      simp only [η,Iso.trans_hom,Functor.mapIso_hom,Functor.comp_map,LAdicSheaf.padicTower_map_succ,
        show (T).map (δ n) = residueValueReduction ℓ n from Functor.ofOpSequence_map_homOfLE_succ _ n]
      exact map_square_counit (E) _ ((C).map (residueValueReduction ℓ n)) _ _
        (boundedPadicResidueIso_reduction ℓ B X n)
  letI (a : ℕᵒᵖ) : IsIso (t.app a) := inferInstanceAs (IsIso (η a.unop).hom)
  letI := NatIso.isIso_of_isIso_app t
  exact asIso t ≪≫ Functor.isoWhiskerRight (quotientResidueTowerIso ℓ).symm (C)

end DimensionGrowth.Deligne
