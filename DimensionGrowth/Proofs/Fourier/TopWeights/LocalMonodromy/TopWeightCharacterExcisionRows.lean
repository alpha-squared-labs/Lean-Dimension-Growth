/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightCharacterTowerLissity
public import DimensionGrowth.Proofs.Fourier.TopWeights.CompactSupports.TopWeightRelativeExcisionActions

/-! Arithmetic realizability in the three positions of relative compact
localization for the integral character-order diagram. The open and closed
parts are extension and direct image of the restrictions of this diagram. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
open BettiPhaseGraph EllipticArtinSchreier
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 350000
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize IrreducibleSpace.connectedSpace

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    {X Y U Z : Scheme.{0}} (g : X ⟶ Y) (J : CompactificationOf (Over.mk g))
    (u : U ⟶ X) [IsOpenImmersion u] (z : Z ⟶ X) [IsClosedImmersion z]
    (cover : Set.range u.base = (Set.range z.base)ᶜ)
local notation "O" => ↥(characterOrder ι ψ)
variable (D : ℕᵒᵖ ⥤ EtaleModules.{0,0} (characterOrder ι ψ) X)
    [IrreducibleSpace Y] (unib : IsGeometricallyUnibranch Y) (x : GeometricPoint Y)
    {K : Type} [Field K] [Finite K] (f : Y ⟶ Spec (.of K)) [LocallyOfFiniteType f]
local notation "H" i:arg => lowerShriekHomology (O) g J (i)
local notation "openRow" i:arg => (D ⋙ etaleModuleOpenPart (O) u) ⋙ H i
local notation "ambientRow" i:arg => D ⋙ H i
local notation "closedRow" i:arg => (D ⋙ etaleModuleClosedPart (O) z) ⋙ H i
local notation "inc" i:arg => relativeCompactOpenArrow (R:=O) g J u D (i)
local notation "proj" i:arg => relativeCompactClosedArrow (R:=O) g J z D (i)
local notation "δ" i:arg j:arg h:arg => relativeCompactExcisionBoundary (R:=O) g J u z cover D (i) (j) (h)
local notation "lf" T:arg => FiniteLissePrecisionAt ι ψ x (T)
local notation "real" T:arg => isRealizableCharacterTower ι ψ x f (T)

include unib cover in
/-- Realizable rows on the open and closed pieces give a realizable ambient
row in the same degree. -/
theorem characterExcision_ambient (i : ℤ)
    (la : lf (openRow i)) (lm : lf (ambientRow i)) (lc : lf (closedRow i))
    (ra : real (openRow i)) (rc : real (closedRow i)) : real (ambientRow i) :=
  isRealizableCharacterTower_of_exact ι ψ unib x f (A:=openRow i) (M:=ambientRow i) (C:=closedRow i) (inc i) (proj i) la.lisse lm.lisse lc.lisse la.finite lm.finite lc.finite
    (fun d ↦ (relativeCompactExcision_stalkExact (R:=O) g J u z cover D x i (i+1) rfl d).1) ra rc

include unib cover in
/-- The preceding closed row and the ambient row give the open row. -/
theorem characterExcision_open (i j : ℤ) (next : i+1=j)
    (lc : lf (closedRow i)) (la : lf (openRow j)) (lm : lf (ambientRow j))
    (rc : real (closedRow i)) (rm : real (ambientRow j)) : real (openRow j) :=
  isRealizableCharacterTower_of_exact ι ψ unib x f (A:=closedRow i) (M:=openRow j) (C:=ambientRow j) (δ i j next) (inc j) lc.lisse la.lisse lm.lisse lc.finite la.finite lm.finite
    (fun d ↦ (relativeCompactExcision_stalkExact (R:=O) g J u z cover D x i j next d).2.2) rc rm

include unib cover in
/-- The ambient row and the following open row give the closed row. -/
theorem characterExcision_closed (i j : ℤ) (next : i+1=j)
    (lm : lf (ambientRow i)) (lc : lf (closedRow i)) (la : lf (openRow j))
    (rm : real (ambientRow i)) (ra : real (openRow j)) : real (closedRow i) :=
  isRealizableCharacterTower_of_exact ι ψ unib x f (A:=ambientRow i) (M:=closedRow i) (C:=openRow j) (proj i) (δ i j next) lm.lisse lc.lisse la.lisse lm.finite lc.finite la.finite
    (fun d ↦ (relativeCompactExcision_stalkExact (R:=O) g J u z cover D x i j next d).2.1) rm ra

end DimensionGrowth.Deligne
