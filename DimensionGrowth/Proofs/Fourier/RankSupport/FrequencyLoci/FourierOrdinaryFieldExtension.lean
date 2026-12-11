/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleModuleDerivedFunctors
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmallEtaleModuleInverseImage
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothBaseChange.FieldExtensionBaseChange
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Kunneth.BaseChangeOverField
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothBaseChange.SmoothLimitBaseChangeHolds
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ProperBaseChange.ModuleProperVanishing
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Purity.RelativeCurveHigherVanishing
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ArtinSchreierSequence.ModuleSequence
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LAdicSheaves.UnderlyingTower

/-! Ordinary étale direct images with invertible cyclic coefficients
commute with extension of the ground field (Stacks, Tag 0F1C). -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology Stacks.EtaleCohomology
  Stacks.EtaleCohomology.FieldExtensionBaseChange
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

local notation "I" R:arg f:arg => etaleModuleInverseImage.{0,0} R f
local notation "D" R:arg f:arg => etaleModuleDirectImage.{0,0} R f
local notation "A" R:arg X:arg => EtaleModules.{0,0} R X

/-- The ordinary higher direct images of arbitrary sheaves of ℤ/N-modules
commute with any extension of the ground field when N is invertible. -/
def ordinaryImage_fieldExtensionIso (k L : Type) [Field k] [Field L] [Algebra k L]
    (N : ℕ) (unit : IsUnit (N : k)) {X Y : Scheme.{0}}
    (p : Y ⟶ Spec (.of k)) (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    (F : A (ZMod N) X) (q : ℕ) :
    let t := Spec.map (CommRingCat.ofHom (algebraMap k L))
    (I (ZMod N) (pullback.snd t p)).obj (((D (ZMod N) f).rightDerived q).obj F) ≅
      ((D (ZMod N) (FieldExtensionBaseChange.baseChangeMap t p (f ≫ p) f rfl)).rightDerived q).obj
        ((I (ZMod N) (pullback.snd t (f ≫ p))).obj F) := by
  let t := Spec.map (CommRingCat.ofHom (algebraMap k L))
  let u := pullback.snd t p
  let v := pullback.snd t (f ≫ p)
  let g := FieldExtensionBaseChange.baseChangeMap t p (f ≫ p) f rfl
  have w : g ≫ u = v ≫ f := baseChangeMap_snd _ _ _ _ _
  let G := (etaleModuleForgetAb.{0,0} (ZMod N) X).obj F
  have tors := BaseChangeOverField.isPrimeToCharacteristicTorsion_of_zsmul_eq_zero k
    (n := (N : ℤ)) (by simpa using unit) G (by
      intro U x
      rw [natCast_zsmul]
      have h := congrArg (fun h : G ⟶ G ↦ (h.hom.app (Opposite.op U)).hom x)
        (Purity.nsmul_id_etaleModuleForgetUniv_zmod F)
      change (((N • 𝟙 G).hom.app (Opposite.op U)).hom x) = 0 at h
      rwa [abelianSheaf_nsmul_app] at h)
  let bc := (higherBaseChangeMapAb u f g v w q).app G
  have : IsIso bc := isIso_higherBaseChangeMapAb_app_of_isIso_derived u f g v w G
    (isIso_smallEtaleDerivedBaseChangeAb_baseChange k L p (f ≫ p) f rfl
      smoothLimitBaseChange_holds _ (BaseChangeOverField.isPrimeToCharacteristicTorsion_homology_single G tors)) q
  apply (Stacks.ArtinSchreier.etaleModuleForgetZModFullyFaithful _ N).preimageIso
  exact ((etaleModuleForgetInverseImageIso.{0,0} (ZMod N) u).app _).symm ≪≫
    (etaleAbelianInverseImage.{0,0} u).mapIso (etaleModuleForgetRightDerivedDirectImageIso (ZMod N) f F q) ≪≫
    ((smallEtalePullbackAbIsoEtaleAbelianInverseImage u).app _).symm ≪≫ asIso bc ≪≫
    ((smallEtalePushforwardAb g).rightDerived q).mapIso ((smallEtalePullbackAbIsoEtaleAbelianInverseImage v).app G ≪≫
      (etaleModuleForgetInverseImageIso.{0,0} (ZMod N) v).app F) ≪≫
    (etaleModuleForgetRightDerivedDirectImageIso (ZMod N) g _ q).symm

end DimensionGrowth.Fourier
