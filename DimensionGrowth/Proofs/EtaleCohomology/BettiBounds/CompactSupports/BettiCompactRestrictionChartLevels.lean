/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.CompactSupports.BettiCompactRestrictionChart
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ConstantLevelExtComparison

/-! A match of the actual dyadic towers on a geometric section identifies
the native residue-ring sheaves used by the Poincaré pairing at every level. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry AlgebraicGeometry.SmallEtale
open Stacks.EtaleCohomology Opposite
namespace DimensionGrowth.BettiPhaseGraph
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
variable (B : BigEtaleSite.{0}) (S T : B.Scheme) [IsNoetherian S.obj] [IsNoetherian T.obj]
  [adj : ∀ (n : ℕ) (S T : B.Scheme) (g : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B g).sheafPushforwardContinuous
      (ModuleCat.{1} (ZMod (2^(n+1)))) (SmallEtale.topology B S.obj S.property) (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [shV : ∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property),
    HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V) (ModuleCat.{1} (ZMod (2^(n+1))))]
  [shT : ∀ (n : ℕ) (T : B.Scheme), HasWeakSheafify (SmallEtale.topology B T.obj T.property) (ModuleCat.{1} (ZMod (2^(n+1))))]
  (F : LAdicSheaf.{0,1} B S 2) (G : LAdicSheaf.{0,1} B T 2)
  {X Y : Scheme.{0}} (a : X ⟶ S.obj) (b : Y ⟶ T.obj) (i : Y ⟶ X)
local notation "pull" R:arg g:arg => etaleModuleInverseImage.{0,0} R g
local notation "Λ" n:arg => ZMod (2^(n+1))
local notation "M" n:arg => LAdicSheaf.etaleLevel B S 2 F n
local notation "N" n:arg => LAdicSheaf.etaleLevel B T 2 G n
local notation "T₁" => LAdicSheaf.padicTower B S 2 F
local notation "T₂" => LAdicSheaf.padicTower B T 2 G

def chartRestrictionResidueIso (e : (T₂) ⋙ pull ℤ_[2] b ≅ (T₁) ⋙ pull ℤ_[2] a ⋙ pull ℤ_[2] i) (n : ℕ) :
    (pull (Λ n) b).obj (N n) ≅ (pull (Λ n) i).obj ((pull (Λ n) a).obj (M n)) := by
  let π := PadicInt.toZModPow (p:=2) (n+1)
  let R := etaleModuleRestrictScalars π Y
  have : R.Full := full_etaleModuleRestrictScalars_of_surjective (ρ:=π) Y (ZMod.ringHom_surjective π)
  let s := (sheafEquivRestrictScalarsIso B S.obj S.property π).app (F.level n)
  let t := (sheafEquivRestrictScalarsIso B T.obj T.property π).app (G.level n)
  exact R.preimageIso (((etaleModuleInverseImageRestrictScalars π b).app (N n)).symm ≪≫
    (pull ℤ_[2] b).mapIso t ≪≫ e.app (op n) ≪≫ (pull ℤ_[2] i).mapIso
    ((pull ℤ_[2] a).mapIso s.symm ≪≫ (etaleModuleInverseImageRestrictScalars π a).app (M n)) ≪≫
    (etaleModuleInverseImageRestrictScalars π i).app ((pull (Λ n) a).obj (M n)))

/-- On a commuting chart square it suffices to identify the integral lattices
on the arithmetic schemes before passing to the algebraic closure. -/
def chartRestrictionResidueIso_of_arithmetic (v : T.obj ⟶ S.obj) (comm : b ≫ v = i ≫ a)
    (e : (T₁) ⋙ pull ℤ_[2] v ≅ (T₂)) (n : ℕ) :
    (pull (Λ n) b).obj (N n) ≅ (pull (Λ n) i).obj ((pull (Λ n) a).obj (M n)) := by
  let c : (pull ℤ_[2] v) ⋙ (pull ℤ_[2] b) ≅ (pull ℤ_[2] a) ⋙ (pull ℤ_[2] i) :=
    (etaleModuleInverseImageCompIso ℤ_[2] b v).symm ≪≫ eqToIso (congrArg (etaleModuleInverseImage.{0,0} ℤ_[2]) comm) ≪≫
      etaleModuleInverseImageCompIso ℤ_[2] i a
  exact chartRestrictionResidueIso B S T F G a b i
    (Functor.isoWhiskerRight e.symm (pull ℤ_[2] b) ≪≫ Functor.isoWhiskerLeft (T₁) c) n

end DimensionGrowth.BettiPhaseGraph
