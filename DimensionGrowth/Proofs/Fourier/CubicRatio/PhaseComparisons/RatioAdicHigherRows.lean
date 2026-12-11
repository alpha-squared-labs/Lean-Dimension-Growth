/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioAdicStalkTorsion
public import DimensionGrowth.Proofs.Fourier.CubicRatio.Tori.RatioTorusRelativeRows
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.HigherDirectImageShriekLevelIsogeny
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LAdicStalkSheafFiberLimit

/-! Pointwise rational vanishing of the actual adic compact direct image
uniformly kills the raw complex of finite-precision compact rows, including
its unstable classes. -/
public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
open Opposite
namespace DimensionGrowth.RatioLeray
open DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (B : BigEtaleSite.{0})
  [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
    ((smallEtaleBaseChange B g).sheafPushforwardContinuous (ModuleCat.{1} (ZMod (2 ^ (n+1))))
      (SmallEtale.topology B S.obj S.property) (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property),
    HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V) (ModuleCat.{1} (ZMod (2 ^ (n+1))))]
  [∀ (n : ℕ) (T : B.Scheme), HasWeakSheafify (SmallEtale.topology B T.obj T.property) (ModuleCat.{1} (ZMod (2 ^ (n+1))))]
  {X Y : B.Scheme} [IsNoetherian X.obj] [IsNoetherian Y.obj]

set_option maxHeartbeats 800000 in
/-- The integral level tower itself has a uniform exponent as soon as
the rational stalks of its adic sheaf vanish at a conservative family of
geometric points. -/
theorem adicTower_uniform_of_rationalStalks (F : LAdicSheaf.{0,1} B Y 2)
    {ι : Type} (s : ι → GeometricPoint Y.obj)
    (points : (ObjectProperty.ofObj (fun i ↦ Scheme.pointSmallEtale (s i).hom)).IsConservativeFamilyOfPoints)
    (van : ∀ i, Subsingleton (LAdicSheaf.rationalStalkLeft B Y 2 F (s i))) :
    ∃ b : ℕ, (2^b : ℕ) • 𝟙 (LAdicSheaf.padicTower B Y 2 F) = 0 := by
  obtain ⟨b,kill⟩ := finiteStalk_uniform_of_rationalZero B Y F
  refine ⟨b,NatTrans.ext (funext fun n ↦ ?_)⟩
  let Φ₀ (i : ι) := (Scheme.pointSmallEtale (s i).hom).sheafFiber (A:=ModuleCat.{1} ℤ_[2])
  have faithful : JointlyReflectIsomorphisms Φ₀ := by
    let _ : PreservesColimits (forget₂ (ModuleCat.{1} ℤ_[2]) AddCommGrpCat.{1}) :=
      ModuleCat.forget₂PreservesColimitsOfSize.{1,0,1,1} _
    let _ : PreservesFilteredColimits (forget (ModuleCat.{1} ℤ_[2])) :=
      comp_preservesFilteredColimits (forget₂ (ModuleCat.{1} ℤ_[2]) AddCommGrpCat) (forget AddCommGrpCat)
    constructor
    intro V W f hf
    apply ((points.ofObj_ulift.{1}.jointlyReflectIsomorphisms (ModuleCat.{1} ℤ_[2])).isIso_iff f).mpr
    rintro ⟨_,⟨i⟩⟩
    exact (NatIso.isIso_map_iff (GrothendieckTopology.Point.sheafFiberUliftNatIso _ _) f).mpr (hf i)
  have : AB5OfSize.{0,0} (ModuleCat.{1} ℤ_[2]) :=
    AlgebraicGeometry.aB5OfSize_moduleCat_of_univLE.{0,1,0} ℤ_[2]
  have (i : ι) : PreservesFiniteLimits (Φ₀ i) := by
    dsimp only [Φ₀]
    infer_instance
  apply faithful.jointlyFaithful.map_injective
  intro i
  let Φ := (Scheme.pointSmallEtale (s i).hom).sheafFiber (A:=ModuleCat.{1} ℤ_[2])
  have : Φ.Additive := Φ.additive_of_preserves_binary_products
  change Φ.map ((2^b : ℕ) • 𝟙 ((LAdicSheaf.padicTower B Y 2 F).obj n)) = Φ.map 0
  rw [Φ.map_nsmul,Φ.map_id,Φ.map_zero]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro w
  change (2^b : ℕ) • w = 0
  let e := (padicLevelStalkFiberIso (s i) F n.unop).toLinearEquiv
  obtain ⟨z,rfl⟩ := e.surjective w
  exact (map_nsmul e (2^b) z).symm.trans
    ((congrArg e (show (2^b : ℕ) • z = 0 from kill (s i) (van i) n.unop z)).trans (map_zero e))

private theorem retract_annihilator {A : Type*} [Category* A] [Preadditive A] {V W : A}
    (i : V ⟶ W) (p : W ⟶ V) (a b : ℕ) (fac : i ≫ p = (2^a : ℕ) • 𝟙 V)
    (kill : (2^b : ℕ) • 𝟙 W = 0) : (2^(b+a) : ℕ) • 𝟙 V = 0 := by
  calc
    (2^(b+a) : ℕ) • 𝟙 V = (2^b : ℕ) • (i ≫ p) := by rw [pow_add,mul_smul,fac]
    _ = i ≫ ((2^b : ℕ) • 𝟙 W) ≫ p := by rw [Preadditive.nsmul_comp,Category.id_comp,Preadditive.comp_nsmul]
    _ = 0 := by rw [kill,zero_comp,comp_zero]

variable (g : X ⟶ Y) [LocallyOfFiniteType (B.inclusion.map g)] [QuasiCompact (B.inclusion.map g)]
    [IsSeparated (B.inclusion.map g)] (j : CompactificationOf (Over.mk (B.inclusion.map g)))
    (G : LAdicSheaf.{0,1} B X 2) (q : ℕ)
local notation "F" => LAdicSheaf.higherDirectImageShriek B 2 g j G q

/-- From the rational stalks of the adic compact direct image to the
tower of the actual levelwise compact direct images of the original lattice.
The two integral isogenies account both for flat replacement of the input
and the stable-image replacement of the direct image. -/
theorem actualCompactRow_zero_of_rationalStalks {ι : Type} (s : ι → GeometricPoint Y.obj)
    (points : (ObjectProperty.ofObj (fun i ↦ Scheme.pointSmallEtale (s i).hom)).IsConservativeFamilyOfPoints)
    (van : ∀ i, Subsingleton (LAdicSheaf.rationalStalkLeft B Y 2 (F) (s i))) :
    IsZero ((binaryDenominators _).Q.obj (LAdicSheaf.padicTower B X 2 G ⋙
      lowerShriekHomology ℤ_[2] (B.inclusion.map g) j q)) := by
  have condition := LAdicSheaf.higherDirectImageShriekCondition_of_lowerShriekConstructibilityInput B 2
    g j (lowerShriekConstructibilityInput B) G q
  obtain ⟨b,h⟩ := adicTower_uniform_of_rationalStalks B (F) s points van
  have h' := retract_annihilator (LAdicSheaf.lowerShriekTowerToHigherDirectImageShriek B 2 g j G q condition)
    (LAdicSheaf.higherDirectImageShriekToLowerShriekTower B 2 g j G q condition) _ b
    (LAdicSheaf.lowerShriekTowerToHigherDirectImageShriek_comp B 2 g j G q condition) h
  exact (binaryLocalization_isZero_iff _ _).mpr ⟨_,retract_annihilator
    (LAdicSheaf.levelsToLowerShriekTower B 2 g j G q) (LAdicSheaf.lowerShriekTowerToLevels B 2 g j G q) _ _
    (LAdicSheaf.levelsToLowerShriekTower_comp B 2 g j G q) h'⟩

end DimensionGrowth.RatioLeray
