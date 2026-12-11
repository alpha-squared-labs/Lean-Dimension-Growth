/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierKummerLine
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiOrderCoordinateRanks
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.AffineLineFourierKernel

/-! The sheaf tensor used by the original sign diagram agrees, naturally
in its first argument, with the tensor on the large coefficient site. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph
open EtaleCompactSections EtaleLinearHom
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules
  Deligne.smallEtaleModuleLift_preservesSheafification hasSheafify_etaleModules_fourierKernel

variable (R : Type) [CommRing R] {X : Scheme.{0}}
local notation "M" => ModuleCat.{0} R
local notation "N" => ModuleCat.{1} R
local notation "up" => ModuleCat.uliftFunctor.{1,0} R
local notation "J" => X.smallEtaleTopology
local notation "W" => (Functor.whiskeringRight X.Etaleᵒᵖ (M) (N)).obj (up)
local notation "L" => sheafCompose (J) (up)
local notation "sh" A:arg => presheafToSheaf (J) A
local notation "q" A:arg => sheafToPresheaf (J) A

private def liftedPresheafTensor (P : X.Etaleᵒᵖ ⥤ M) :
    (W) ⋙ tensorRight (P ⋙ up) ≅ tensorRight P ⋙ (W) := by
  let component (A B : M) : ((up).obj A ⊗ (up).obj B) ≅ (up).obj (A ⊗ B) :=
    ((TensorProduct.congr (ULift.moduleEquiv : ULift.{1} A ≃ₗ[R] A)
      (ULift.moduleEquiv : ULift.{1} B ≃ₗ[R] B)).trans ULift.moduleEquiv.symm).toModuleIso
  refine NatIso.ofComponents (fun F ↦ NatIso.ofComponents (fun x ↦ component (F.obj x) (P.obj x)) ?_) ?_
  · intro x y h
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro a b
    rfl
  · intro F G h
    apply NatTrans.ext
    funext x
    apply ModuleCat.hom_ext
    apply TensorProduct.ext'
    intro a b
    rfl

/-- For the sign coefficient, this comparison preserves all the transition
maps of the integral additive tower, including reduction modulo two. -/
@[no_expose] def liftedTensorCoefficientRight (F : ModSheaf X R) :
    tensorCoefficientRight F ⋙ L ≅ L ⋙ tensorRight ((L).obj F) := by
  let S := sh (N)
  let a := (sheafComposeNatIso (J) (up) (sheafificationAdjunction (J) (M))
    (sheafificationAdjunction (J) (N))).symm
  let e : (q (M) ⋙ tensorRight F.obj) ⋙ (sh (M) ⋙ L) ≅
      ((L) ⋙ q (N) ⋙ tensorRight ((L).obj F).obj) ⋙ S :=
    Functor.isoWhiskerLeft (q (M) ⋙ tensorRight F.obj) a ≪≫
      Functor.isoWhiskerRight (Functor.isoWhiskerLeft (q (M)) (liftedPresheafTensor R F.obj).symm) S
  let T := (L) ⋙ q (N)
  let t : (T ⋙ tensorRight ((L).obj F).obj) ⋙ S ≅
      (T ⋙ S) ⋙ tensorRight (S.obj ((L).obj F).obj) :=
    NatIso.ofComponents (fun G ↦ (Functor.Monoidal.μIso S (T.obj G) ((L).obj F).obj).symm)
      (fun h ↦ (Functor.OplaxMonoidal.δ_natural_left S (T.map h) ((L).obj F).obj).symm)
  exact e ≪≫ t ≪≫ Functor.isoWhiskerRight (Functor.isoWhiskerLeft (L) (sheafificationNatIso (J) (N)).symm) _ ≪≫
    Functor.isoWhiskerLeft (L) ((curriedTensor _).flip.mapIso (sheafificationIso ((L).obj F)).symm)

end DimensionGrowth.BettiPhaseGraph
