/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioRawCompactFiniteness
public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightLisseExactCompanions
public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightMarkedMonodromyRoots

/-! Frobenius on a raw dyadic diagram is unchanged on passage to an
isogenous adic system. Both composites of the tower comparisons are
powers of two, and the stalk comparison uses every transition map. -/
public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits
  Stacks.EtaleCohomology Stacks.Frobenius Matrix
namespace DimensionGrowth.Deligne
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  SmallEtale.hasWeakSheafify_over_moduleCat_ring SmallEtale.isRightAdjoint_smallEtalePushforward_moduleCat_ring

variable (B : BigEtaleSite.{0}) {Y : B.Scheme} [IsNoetherian Y.obj]
local notation "Sh" => Sheaf Y.obj.smallEtaleTopology (ModuleCat.{1} ℤ_[2])
local notation "rat" => ModuleCat.extendScalars.{0,0,1} (algebraMap ℤ_[2] ℚ_[2])
local notation "limQ" => (lim : (ℕᵒᵖ ⥤ ModuleCat.{1} ℤ_[2]) ⥤ _) ⋙ (rat)
local notation "fib" s:arg => (Scheme.pointSmallEtale (s).hom).sheafFiber (A:=ModuleCat.{1} ℤ_[2])
local notation "sys" F:arg => LAdicSheaf.padicTower B Y 2 (F)

omit [AlgebraicGeometry.IsNoetherian Y.obj] in
/-- Inverting two takes an isogeny of raw towers to an isomorphism on
the rationalized limit of geometric stalks. -/
theorem isIso_rationalStalkLimit_of_isogeny (s : GeometricPoint Y.obj) {S T : ℕᵒᵖ ⥤ Sh}
    (a : S ⟶ T) (b : T ⟶ S) (n : ℕ)
    (ab : a ≫ b = (2^n : ℕ) • 𝟙 S) (ba : b ≫ a = (2^n : ℕ) • 𝟙 T) :
    IsIso ((limQ).map (Functor.whiskerRight a (fib s))) := by
  let W := (Functor.whiskeringRight ℕᵒᵖ _ _).obj (fib s)
  have : (fib s).Additive := Functor.additive_of_preserves_binary_products _
  have : W.Additive := ⟨by intros; exact NatTrans.ext (funext fun _ ↦ (fib s).map_add)⟩
  have : (lim : (ℕᵒᵖ ⥤ ModuleCat.{1} ℤ_[2]) ⥤ _).Additive := Functor.additive_of_preserves_binary_products _
  let E := W ⋙ (limQ)
  have : E.Additive := inferInstanceAs ((W ⋙ lim ⋙ (rat)).Additive)
  have h := E.congr_map ab
  have h' := E.congr_map ba
  rw [E.map_comp,E.map_nsmul,E.map_id] at h h'
  let c : ℚ_[2] := (2^n : ℕ)
  have nc : c ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ (by decide))
  change IsIso (E.map a)
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  constructor
  · intro u v huv
    have ht := congrArg (E.map b).hom huv
    change ((E.map a) ≫ (E.map b)).hom u = ((E.map a) ≫ (E.map b)).hom v at ht
    rw [h] at ht
    change (2^n : ℕ) • u = (2^n : ℕ) • v at ht
    rw [← Nat.cast_smul_eq_nsmul ℚ_[2],← Nat.cast_smul_eq_nsmul ℚ_[2]] at ht
    exact (smul_right_injective _ nc) ht
  · intro v
    refine ⟨(E.map b).hom (c⁻¹ • v),?_⟩
    have hx := ConcreteCategory.congr_hom h' (c⁻¹ • v)
    change (E.map a).hom ((E.map b).hom _) = (2^n : ℕ) • (c⁻¹ • v) at hx
    rw [hx,←Nat.cast_smul_eq_nsmul ℚ_[2]]
    change c • c⁻¹ • v = v
    rw [smul_smul,mul_inv_cancel₀ nc,one_smul]

variable (F : LAdicSheaf.{0,1} B Y 2) (D : ℕᵒᵖ ⥤ Sheaf Y.obj.smallEtaleTopology (ModuleCat.{1} ℤ_[2]))
    (a : LAdicSheaf.padicTower B Y 2 F ⟶ D) (b : D ⟶ LAdicSheaf.padicTower B Y 2 F) (n : ℕ)
    (ab : a ≫ b = (2^n : ℕ) • 𝟙 _) (ba : b ≫ a = (2^n : ℕ) • 𝟙 _)

include b n ab ba in
/-- At every finite residue field the stable adic stalk and the actual
raw rational stalk are isomorphic with their specified Frobenius. -/
theorem adicRawTower_stalkFrobenius (y : Y.obj) [fin : Finite (Y.obj.residueField y)] :
    let s := geometricPointAt Y.obj y
    ∃ e : ModuleCat.of ℚ_[2] (LAdicSheaf.rationalStalkLeft B Y 2 F s) ≅
        (limQ).obj (D ⋙ (fib s)),
      ModuleCat.ofHom (LAdicSheaf.rationalStalkFrobenius B Y 2 F y fin) ≫ e.hom =
        e.hom ≫ (limQ).map (Functor.whiskerLeft D (frobeniusStalkFunctor (ModuleCat.{1} ℤ_[2]) Y.obj y)) := by
  let s := geometricPointAt Y.obj y
  let j := LAdicSheaf.stalkSheafFiberLimitMap s F
  have : IsIso j := (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨LAdicSheaf.injective_stalkSheafFiberLimitMap s F,RatioLeray.adicStalk_surjective_classicalLimit B F s⟩
  let φ := Functor.whiskerRight a (fib s)
  have : IsIso ((limQ).map φ) := isIso_rationalStalkLimit_of_isogeny B s a b n ab ba
  let fr := frobeniusStalkFunctor (ModuleCat.{1} ℤ_[2]) Y.obj y
  let w := ModuleCat.ofHom (LAdicSheaf.stalkEnd B Y 2 F (frobeniusPointHom Y.obj y))
  have hw : w ≫ j = j ≫ limMap (Functor.whiskerLeft (sys F) fr) :=
    LAdicSheaf.stalkSheafFiberLimitMap_stalkEnd s F (frobeniusPointHom Y.obj y)
  have sep : Functor.whiskerLeft (sys F) fr ≫ φ = φ ≫ Functor.whiskerLeft D fr :=
    NatTrans.ext (funext fun m ↦ (fr.naturality (a.app m)).symm)
  refine ⟨(rat).mapIso (asIso j) ≪≫ asIso ((limQ).map φ),?_⟩
  exact comm_comp_of_comm (functor_map_comp_eq_of_comp_eq (rat) hw)
    (functor_map_comp_eq_of_comp_eq (limQ) sep)

end DimensionGrowth.Deligne
