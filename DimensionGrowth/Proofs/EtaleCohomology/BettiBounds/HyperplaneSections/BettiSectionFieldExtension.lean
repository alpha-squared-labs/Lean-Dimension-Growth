/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Coefficients.BettiOrderArithmeticChart
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionTowerLevels
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Incidence.BettiMultiplierKernelTower
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.LowerShriekHomologyBaseChange

/-! A section may be defined over a finite extension. On a common geometric
chart, the trace through either finite field gives the same integral sheaf
tower. Its compact rank is independent of the chosen compactification. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Stacks.EtaleCohomology
namespace DimensionGrowth.BettiPhaseGraph
open EllipticArtinSchreier EtaleLinearHom EtaleCompactSections
attribute [local instance] HasDerivedCategory.standard
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (L M : Type) [Field L] [Fintype L] [Algebra k L] [Field M] [Fintype M] [Algebra k M]
    {A : Type} [CommRing A] [Nontrivial A] [ak : Algebra k A] [Algebra L A] [Algebra M A]
    [tl : IsScalarTower k L A] [tm : IsScalarTower k M A] (r : A)
local notation "O" => ↥(characterOrder ι ψ)
local notation "X" => Spec (.of A)
local notation "D" E:arg => orderTraceDiagram ι ψ E r
local notation "extO" => extendCoeff (X) (characterOrderMap ι ψ).toRingHom

/-- The additive character on both finite models is the trace extension of
the same character on the ground field. The isomorphism preserves all precision maps. -/
@[no_expose] def orderTraceDiagram_changeField (odd : ringChar k ≠ 2) : D L ≅ D M :=
  (traceOrderDiagramIso ι ψ L r).symm ≪≫
    Functor.isoWhiskerRight (traceCoordinateTowerIso L r odd ≪≫ (traceCoordinateTowerIso M r odd).symm) (extO) ≪≫
    traceOrderDiagramIso ι ψ M r

variable {Ω : Type} [Field Ω] [IsSepClosed Ω] (g : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of Ω))
    [sep : IsSeparated g] [ft : LocallyOfFiniteType g] [qc : QuasiCompact g]
    (J J' : CompactificationOf (Over.mk g))
local notation "single" => DerivedCategory.Plus.singleFunctor (EtaleModules.{0,0} (O) (X)) (0:ℤ)

include ak tl tm sep ft qc in
/-- After a common additive coefficient functor (including tensor with the
same sign line), compact cohomology compares arbitrary compactifications. -/
theorem orderTraceCompactRank_changeField
    (U : ModSheaf (Spec (CommRingCat.of A)) (O) ⥤ EtaleModules.{0,0} (O) (Spec (CommRingCat.of A))) [U.Additive] (odd : ringChar k ≠ 2) (q : ℤ) :
    multiplierCompactOrderRank ι ψ g J q ((D L) ⋙ U) = multiplierCompactOrderRank ι ψ g J' q ((D M) ⋙ U) := by
  let V := (D M) ⋙ U ⋙ (single)
  have tors (n : ℕᵒᵖ) : isTorsionPlus.{0,0} (O) (X) (V.obj n) :=
    isTorsionPlus_of_nsmul_id_eq_zero _ (2^n.unop) (pow_pos (by decide) _)
      (coefficientAnnihilator_map (U ⋙ (single)) (orderTraceDiagram_exponent ι ψ M r n.unop))
  let T := (isTorsionPlus.{0,0} (O) (X)).lift V tors
  let comparison := Functor.isoWhiskerLeft T (derivedLowerShriekCompactificationIso g J J' (O))
  exact multiplierCompactOrderRank_congr ι ψ g g J J' q q _ _ (Functor.isoWhiskerRight (Functor.isoWhiskerRight (orderTraceDiagram_changeField ι ψ L M r odd) U)
    (multiplierCompactDegree (O) g J q) ≪≫
    Functor.isoWhiskerRight comparison (DerivedCategory.Plus.homologyFunctor _ q))

end DimensionGrowth.BettiPhaseGraph
