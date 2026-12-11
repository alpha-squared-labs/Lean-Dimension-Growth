/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactCoefficientTower
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleCoefficientSquareMap

/-! Extension by zero commutes with an arbitrary change of coefficient rings.
The comparison identifies the actual additive transition of a compactified
coefficient tower with the map induced by scalar extension. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry
namespace DimensionGrowth.EtaleCompactSections
open EtaleLinearHom

variable {X S : Scheme.{0}} (j : X ⟶ S) [IsOpenImmersion j]
  {R L : Type} [CommRing R] [CommRing L] (h : R →+* L)

local notation "JR" => extensionByZeroAdjunction (R := R) j
local notation "JL" => extensionByZeroAdjunction (R := L) j
local notation "RX" => restrictCoeff X h
local notation "CS" => coeffAdj S h
local notation "CX" => coeffAdj X h
local notation "A" => Adjunction.comp (JR) (CS)
local notation "B" => Adjunction.comp (CX) (JL)

/-- Restriction to an étale open and restriction of coefficients commute
on sections. Their two left adjoints therefore commute on sheaves. -/
def extensionByZeroCoeffIso :
    extensionByZero j R ⋙ extendCoeff S h ≅ extendCoeff X h ⋙ extensionByZero j L :=
  (A).leftAdjointUniq (B)

variable {F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R)}
  {G : Sheaf X.smallEtaleTopology (ModuleCat.{0} L)}
  (v : F ⟶ (restrictCoeff X h).obj G)

/-- Identify the map itself by applying both adjunctions, in each order. -/
theorem extendCoefficientMap_baseChange :
    extendSheafMap h (extendCoefficientMap j h v) =
      (extensionByZeroCoeffIso j h).hom.app F ≫ (extensionByZero j L).map (extendSheafMap h v) := by
  let f := extendSheafMap h v
  let w := (extensionByZeroCoeffIso j h).hom.app F
  let g := (extensionByZero j L).map f
  have left : (A).homEquiv F _ (extendSheafMap h (extendCoefficientMap j h v)) =
      v ≫ (RX).map ((JL).unit.app G) := by
    rw [Adjunction.comp_homEquiv]
    change (JR).homEquiv F _ ((CS).homEquiv _ _ (extendSheafMap h _)) = _
    rw [coeffAdj_extendSheafMap]
    exact ((JR).homEquiv F _).apply_symm_apply _
  have right : (B).homEquiv F _ g = v ≫ (RX).map ((JL).unit.app G) := by
    rw [Adjunction.comp_homEquiv]
    change (CX).homEquiv F _ ((JL).homEquiv _ _ g) = _
    have e : (JL).homEquiv _ _ g = f ≫ (JL).unit.app G := by
      rw [Adjunction.homEquiv_unit]
      exact ((JL).unit.naturality f).symm
    rw [e, Adjunction.homEquiv_naturality_right]
    exact congrArg (· ≫ (RX).map ((JL).unit.app G)) (coeffAdj_extendSheafMap h v)
  apply ((A).homEquiv F _).injective
  change _ = (A).homEquiv F _ (w ≫ g)
  let second := B
  have eq := (A).homEquiv_leftAdjointUniq_hom_app
    (F' := extendCoeff X h ⋙ extensionByZero j L) second F
  let T := (openSite j).sheafPushforwardContinuous (ModuleCat.{0} L)
    X.smallEtaleTopology S.smallEtaleTopology ⋙ RX
  have unitComp := congrArg (fun z ↦ z ≫ T.map g) eq
  exact left.trans (right.symm.trans
    (((B).homEquiv_unit F _ g).trans (unitComp.symm.trans ((A).homEquiv_naturality_right w g).symm)))

/-- Base-changing the compactified module sheaf gives its prescribed
lower-coefficient sheaf whenever the same holds on the open. -/
instance extendCoefficientMap_baseChange_isIso [IsIso (extendSheafMap h v)] :
    IsIso (extendSheafMap h (extendCoefficientMap j h v)) := by
  rw [extendCoefficientMap_baseChange]
  infer_instance

end DimensionGrowth.EtaleCompactSections
