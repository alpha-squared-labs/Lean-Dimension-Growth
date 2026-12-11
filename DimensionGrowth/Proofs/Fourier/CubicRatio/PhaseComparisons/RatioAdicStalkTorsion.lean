/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierSignedAdicGenericOpen
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LisseKernelTrace
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.DirectImageLevelStalkBridge

/-! A single binary exponent for all finite stalks of a constructible adic
sheaf at the points where its rational stalk vanishes. -/
public noncomputable section
open AlgebraicGeometry AlgebraicGeometry.SmallEtale CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.RatioLeray
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (B : BigEtaleSite.{0}) (X : B.Scheme)
  [∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
    ((smallEtaleBaseChange B g).sheafPushforwardContinuous (ModuleCat.{1} (ZMod (2 ^ (n+1))))
      (SmallEtale.topology B S.obj S.property) (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property),
    HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V) (ModuleCat.{1} (ZMod (2 ^ (n+1))))]
  [∀ n : ℕ, HasWeakSheafify (SmallEtale.topology B X.obj X.property) (ModuleCat.{1} (ZMod (2 ^ (n+1))))]
  [IsNoetherian X.obj] (F : LAdicSheaf.{0,1} B X 2)

/-- The integral exponent depends only on the adic sheaf. One tests only
the rational stalk at the point in question. Uniformity in the stalk and
the precision follows from the global torsion-free model. -/
theorem finiteStalk_uniform_of_rationalZero :
    ∃ b : ℕ, ∀ s : GeometricPoint X.obj, Subsingleton (LAdicSheaf.rationalStalkLeft B X 2 F s) →
      ∀ n (w : finiteLevelStalk B X 2 F s n), (2^b : ℕ) • w = 0 := by
  let b := LAdicSheaf.torsionBound F
  let M := LAdicSheaf.torsionFreeModel F b
  let α := LAdicSheaf.toTorsionFreeModel F b
  let β := LAdicSheaf.fromTorsionFreeModel F b
  have ab : α ≫ β = (2^b : ℕ) • 𝟙 F := LAdicSheaf.toTorsionFreeModel_comp_fromTorsionFreeModel F b
  have ba : β ≫ α = (2^b : ℕ) • 𝟙 M := LAdicSheaf.fromTorsionFreeModel_comp_toTorsionFreeModel F b
  refine ⟨b,fun s van n w ↦ ?_⟩
  let T := LAdicSheaf.flatLevelTrivialization M s (fun i ↦ LAdicSheaf.isPowExact_finiteLevelStalk M s i
    (LAdicSheaf.powExact_torsionFreeModel_level F le_rfl i))
  have : Subsingleton (LAdicSheaf.rationalStalkLeft B X 2 M s) :=
    (LAdicSheaf.bijective_rationalStalkMap_of_isogeny α β b ab ba s).surjective.subsingleton
  have : Subsingleton (Fin (LAdicSheaf.flatStalkRank M s) → ℚ_[2]) := T.rationalStalkEquiv.surjective.subsingleton
  let : IsEmpty (Fin (LAdicSheaf.flatStalkRank M s)) := ⟨fun j ↦
    (one_ne_zero : (1:ℚ_[2]) ≠ 0) (congrFun (Subsingleton.elim (1 : Fin (LAdicSheaf.flatStalkRank M s) → ℚ_[2]) 0) j)⟩
  have : Subsingleton (finiteLevelStalk B X 2 M s n) := (T.equiv n).injective.subsingleton
  have zero := Subsingleton.elim ((finiteLevelStalkMap α s n).hom w) 0
  rw [← finiteLevelStalkMap_nsmul_id_apply s F n (2^b) w,←ab,finiteLevelStalkMap_comp,
    ModuleCat.hom_comp,LinearMap.comp_apply,zero,map_zero]

end DimensionGrowth.RatioLeray
