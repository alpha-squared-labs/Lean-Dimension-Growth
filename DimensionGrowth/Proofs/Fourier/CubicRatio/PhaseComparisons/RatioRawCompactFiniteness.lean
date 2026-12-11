/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioRawCompactStalk

/-! Finiteness of the rationalized raw compact stalk, including classes
which need not lift in the original finite-level direct images. -/
public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Opposite
namespace DimensionGrowth.RatioLeray
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
variable (B : BigEtaleSite.{0})
  [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
    ((smallEtaleBaseChange B g).sheafPushforwardContinuous (ModuleCat.{1} (ZMod (2 ^ (n+1))))
      (SmallEtale.topology B S.obj S.property) (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property),
    HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V) (ModuleCat.{1} (ZMod (2 ^ (n+1))))]
  [∀ (n : ℕ) (T : B.Scheme), HasWeakSheafify (SmallEtale.topology B T.obj T.property) (ModuleCat.{1} (ZMod (2 ^ (n+1))))]
  {X Y : B.Scheme} [IsNoetherian X.obj] [IsNoetherian Y.obj]



/-- Every compatible sequence of germs on Mathlib's site is obtained from
the corresponding adic stalk on the bounded small étale site. -/
theorem adicStalk_surjective_classicalLimit (F : LAdicSheaf.{0,1} B Y 2) (s : GeometricPoint Y.obj) :
    Function.Surjective (LAdicSheaf.stalkSheafFiberLimitMap s F).hom := by
  let D := LAdicSheaf.padicTower B Y 2 F ⋙ (Scheme.pointSmallEtale s.hom).sheafFiber
  let e (n : ℕ) := (padicLevelStalkFiberIso s F n).toLinearEquiv
  intro v
  let a (n : ℕ) := (e n).symm ((limit.π D (op n)).hom v)
  have compatible (n) : LAdicSheaf.stalkTransition B Y 2 F s n (a (n+1)) = a n := by
    apply (e n).injective
    change (padicLevelStalkFiberMap s F n).hom _ = (e n) ((e n).symm _)
    rw [LinearEquiv.apply_symm_apply,padicLevelStalkFiberMap_transition]
    change (((Scheme.pointSmallEtale s.hom).sheafFiber (A:=ModuleCat.{1} ℤ_[2])).map _).hom ((e (n+1)) ((e (n+1)).symm _)) = _
    rw [LinearEquiv.apply_symm_apply]
    have h := ConcreteCategory.congr_hom (limit.w D (homOfLE (n.le_add_right 1)).op) v
    change (((Scheme.pointSmallEtale s.hom).sheafFiber (A:=ModuleCat.{1} ℤ_[2])).map ((LAdicSheaf.padicTower B Y 2 F).map _)).hom _ = _ at h
    rwa [LAdicSheaf.padicTower_map_succ] at h
  let w : LAdicSheaf.stalk B Y 2 F s := ⟨a,compatible⟩
  refine ⟨w,?_⟩
  let d := Types.isLimitEquivSections (isLimitOfPreserves (forget (ModuleCat.{1} ℤ_[2])) (limit.isLimit D))
  apply d.injective
  apply Subtype.ext
  funext n
  obtain ⟨n,rfl⟩ := op_surjective n
  change (limit.π D (op n)).hom ((LAdicSheaf.stalkSheafFiberLimitMap s F).hom w) = _
  rw [LAdicSheaf.stalkSheafFiberLimitMap_π]
  exact (e n).apply_symm_apply _

private theorem finite_of_binaryFactor {C : Type*} [Category* C] [Preadditive C]
    (E : C ⥤ ModuleCat.{1} ℚ_[2]) [E.Additive] {V W : C} (a : V ⟶ W) (t : W ⟶ V)
    (n : ℕ) (fact : a ≫ t = (2^n : ℕ) • 𝟙 V) (fin : Module.Finite ℚ_[2] (E.obj W)) :
    Module.Finite ℚ_[2] (E.obj V) := by
  have eq := E.congr_map fact
  rw [E.map_comp,E.map_nsmul,E.map_id] at eq
  apply Module.Finite.of_surjective (E.map t).hom
  intro v
  let c : ℚ_[2] := (2^n : ℕ)
  have nc : c ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide))
  refine ⟨(E.map a).hom (c⁻¹ • v),?_⟩
  have h := ConcreteCategory.congr_hom eq (c⁻¹ • v)
  change (E.map t).hom ((E.map a).hom _) = (2^n : ℕ) • (c⁻¹ • v) at h
  rw [h,← Nat.cast_smul_eq_nsmul ℚ_[2]]
  change c • c⁻¹ • v = v
  rw [smul_smul,mul_inv_cancel₀ nc,one_smul]

variable (g : X ⟶ Y) [LocallyOfFiniteType (B.inclusion.map g)] [QuasiCompact (B.inclusion.map g)]
    [IsSeparated (B.inclusion.map g)] (J : CompactificationOf (Over.mk (B.inclusion.map g)))
    (G : LAdicSheaf.{0,1} B X 2) (q : ℕ)
local notation "T" => LAdicSheaf.padicTower B X 2 G ⋙ lowerShriekHomology ℤ_[2] (B.inclusion.map g) J q
local notation "F" => LAdicSheaf.higherDirectImageShriek B 2 g J G q
local notation "rat" => ModuleCat.extendScalars.{0,0,1} (algebraMap ℤ_[2] ℚ_[2])


/-- The inverse limit of the raw levelwise compact cohomology stalks is
finite dimensional after rationalization, before any vanishing test. -/
theorem rawCompactStalk_finite (s : GeometricPoint Y.obj) :
    Module.Finite ℚ_[2] ((rat).obj (limit ((T) ⋙ (Scheme.pointSmallEtale s.hom).sheafFiber))) := by
  let Φ := (Scheme.pointSmallEtale s.hom).sheafFiber (A:=ModuleCat.{1} ℤ_[2])
  have : Φ.Additive := Φ.additive_of_preserves_binary_products
  let W := (Functor.whiskeringRight ℕᵒᵖ _ _).obj Φ
  have : W.Additive := ⟨by intros; exact NatTrans.ext (funext fun _ ↦ Φ.map_add)⟩
  have : (lim : (ℕᵒᵖ ⥤ ModuleCat.{1} ℤ_[2]) ⥤ _).Additive := Functor.additive_of_preserves_binary_products _
  let E := W ⋙ lim ⋙ (rat)
  let a := (LAdicSheaf.stalkSheafFiberLimitMap s (F)).hom
  have fin : Module.Finite ℚ_[2] (E.obj (LAdicSheaf.padicTower B Y 2 (F))) :=
    Module.Finite.of_surjective (a.baseChange ℚ_[2]) (LinearMap.baseChange_surjective ℚ_[2]
      (adicStalk_surjective_classicalLimit B (F) s))
  have h := LAdicSheaf.higherDirectImageShriekCondition_of_lowerShriekConstructibilityInput B 2
    g J (lowerShriekConstructibilityInput B) G q
  have mid := finite_of_binaryFactor E (LAdicSheaf.lowerShriekTowerToHigherDirectImageShriek B 2 g J G q h)
    (LAdicSheaf.higherDirectImageShriekToLowerShriekTower B 2 g J G q h) _
    (LAdicSheaf.lowerShriekTowerToHigherDirectImageShriek_comp B 2 g J G q h) fin
  exact finite_of_binaryFactor E (LAdicSheaf.levelsToLowerShriekTower B 2 g J G q)
    (LAdicSheaf.lowerShriekTowerToLevels B 2 g J G q) _
    (LAdicSheaf.levelsToLowerShriekTower_comp B 2 g J G q) mid

end DimensionGrowth.RatioLeray
