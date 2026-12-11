/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioClosedAdicRows
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.TraceFormula.DeligneStrictLocalInvariants

/-! The rational stalk of the adic compact image is controlled by the
rationalized inverse limit of the raw levelwise compact-image stalks. The
two stable-image isogenies need only be applied after taking these stalks. -/
public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.RatioLeray
open DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem subsingleton_of_binaryFactor {C : Type*} [Category* C] [Preadditive C]
    (E : C ⥤ ModuleCat.{1} ℚ_[2]) [E.Additive] {V W : C} (a : V ⟶ W) (t : W ⟶ V)
    (n : ℕ) (fact : a ≫ t = (2^n : ℕ) • 𝟙 V) (van : Subsingleton (E.obj W)) :
    Subsingleton (E.obj V) := by
  have eq := E.congr_map fact
  rw [E.map_comp,E.map_nsmul,E.map_id] at eq
  have zero (v : E.obj V) : v = 0 := by
    have hz := (ConcreteCategory.congr_hom eq v).symm
    change (2^n : ℕ) • v = (E.map t).hom ((E.map a).hom v) at hz
    rw [Subsingleton.elim ((E.map a).hom v) 0,map_zero,← Nat.cast_smul_eq_nsmul ℚ_[2]] at hz
    exact (smul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr (pow_ne_zero n (by decide)))
  exact ⟨fun x y ↦ (zero x).trans (zero y).symm⟩
variable (B : BigEtaleSite.{0})
  [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
    ((smallEtaleBaseChange B g).sheafPushforwardContinuous (ModuleCat.{1} (ZMod (2 ^ (n+1))))
      (SmallEtale.topology B S.obj S.property) (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property),
    HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V) (ModuleCat.{1} (ZMod (2 ^ (n+1))))]
  [∀ (n : ℕ) (T : B.Scheme), HasWeakSheafify (SmallEtale.topology B T.obj T.property) (ModuleCat.{1} (ZMod (2 ^ (n+1))))]
  {X Y : B.Scheme} [IsNoetherian X.obj] [IsNoetherian Y.obj]


variable (g : X ⟶ Y) [LocallyOfFiniteType (B.inclusion.map g)] [QuasiCompact (B.inclusion.map g)]
    [IsSeparated (B.inclusion.map g)] (J : CompactificationOf (Over.mk (B.inclusion.map g)))
    (G : LAdicSheaf.{0,1} B X 2) (q : ℕ)
local notation "T" => LAdicSheaf.padicTower B X 2 G ⋙ lowerShriekHomology ℤ_[2] (B.inclusion.map g) J q
local notation "F" => LAdicSheaf.higherDirectImageShriek B 2 g J G q
local notation "rat" => ModuleCat.extendScalars.{0,0,1} (algebraMap ℤ_[2] ℚ_[2])

/-- Vanishing of the rationalized inverse limit of the actual compact row
at a point gives rational vanishing of the adic direct image there. -/
theorem adicCompactStalkZero_of_rawStalk (s : GeometricPoint Y.obj)
    (van : Subsingleton ((rat).obj (limit ((T) ⋙ (Scheme.pointSmallEtale s.hom).sheafFiber)))) :
    Subsingleton (LAdicSheaf.rationalStalkLeft B Y 2 (F) s) := by
  let Φ := (Scheme.pointSmallEtale s.hom).sheafFiber (A:=ModuleCat.{1} ℤ_[2])
  have : Φ.Additive := Φ.additive_of_preserves_binary_products
  let E := ((Functor.whiskeringRight ℕᵒᵖ _ _).obj Φ) ⋙ lim ⋙ (rat)
  let W := (Functor.whiskeringRight ℕᵒᵖ _ _).obj Φ
  have : W.Additive := ⟨by intros; exact NatTrans.ext (funext fun _ ↦ Φ.map_add)⟩
  have : (lim : (ℕᵒᵖ ⥤ ModuleCat.{1} ℤ_[2]) ⥤ _).Additive := Functor.additive_of_preserves_binary_products _
  have : E.Additive := inferInstanceAs ((W ⋙ lim ⋙ (rat)).Additive)
  have h := LAdicSheaf.higherDirectImageShriekCondition_of_lowerShriekConstructibilityInput B 2
    g J (lowerShriekConstructibilityInput B) G q
  have middle := subsingleton_of_binaryFactor E (LAdicSheaf.lowerShriekTowerToLevels B 2 g J G q)
    (LAdicSheaf.levelsToLowerShriekTower B 2 g J G q) _ (LAdicSheaf.lowerShriekTowerToLevels_comp B 2 g J G q) van
  have : Subsingleton (E.obj (LAdicSheaf.padicTower B Y 2 (F))) := subsingleton_of_binaryFactor E
    (LAdicSheaf.higherDirectImageShriekToLowerShriekTower B 2 g J G q h)
    (LAdicSheaf.lowerShriekTowerToHigherDirectImageShriek B 2 g J G q h) _
    (LAdicSheaf.higherDirectImageShriekToLowerShriekTower_comp B 2 g J G q h) middle
  let a := (LAdicSheaf.stalkSheafFiberLimitMap s (F)).hom
  have : Module.Flat ℤ_[2] ℚ_[2] := IsLocalization.flat ℚ_[2] (nonZeroDivisors ℤ_[2])
  have inj : Function.Injective (a.baseChange ℚ_[2]) := Module.Flat.lTensor_preserves_injective_linearMap a
    (LAdicSheaf.injective_stalkSheafFiberLimitMap s (F))
  exact @Function.Injective.subsingleton _ _ _ inj
    (show Subsingleton (E.obj (LAdicSheaf.padicTower B Y 2 (F))) from inferInstance)

end DimensionGrowth.RatioLeray
