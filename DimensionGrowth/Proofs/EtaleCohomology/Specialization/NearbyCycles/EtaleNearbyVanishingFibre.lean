/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleStrictLocalSchemeComparison
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.LocalAcyclicity.VanishingCyclesFibre
import all StacksFrontier.AlgebraicGeometry.EtaleCohomology.LocalAcyclicity.VanishingCyclesFibre
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.HenselianRings.StrictlyHenselianStrictHenselization
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Mono

/-! Stacks 0GJM. The strict-local generic fibre in the nearby stalk formula
over a strictly henselian local base is its variety of vanishing cycles. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
namespace DimensionGrowth.EtaleBaseChange
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (B : BigEtaleSite.{0}) {X T U : Scheme.{0}} (hX : B.Contains X) (hT : B.Contains T)
  (f : X ⟶ T) (x : GeometricPoint X) (t : GeometricPoint (strictHenselization B T hT (x.map f)))
local notation "srcBase" => strictHenselizationToBase B X hX x
local notation "tgtBase" => strictHenselizationToBase B T hT (x.map f)
local notation "strictMap" => strictHenselizationSquareMap B hX hT f x
local notation "fibreFst" => vanishingCyclesFibreToGeometricPoint B hX hT f x t
local notation "fibreSnd" => vanishingCyclesFibreToStrictHenselization B hX hT f x t
variable (v : U ⟶ t.source) (j : U ⟶ X)
  (square : IsPullback v j (t.hom ≫ strictHenselizationToBase B T hT (x.map f)) f)

/-- The Milnor fibre maps to the given geometric parameter fibre of the family. -/
def vanishingFibreToMember : vanishingCyclesFibre B hX hT f x t ⟶ U :=
  square.lift (fibreFst) ((fibreSnd) ≫ (srcBase)) (by
    rw [Category.assoc, ← strictHenselizationSquareMap_comp B hX hT f x]
    simpa only [← Category.assoc] using congrArg (· ≫ (tgtBase)) (vanishingCyclesFibre_condition B hX hT f x t))

theorem vanishingFibreToMember_comp :
    vanishingFibreToMember B hX hT f x t v j square ≫ j = vanishingCyclesFibreToSource B hX hT f x t :=
  square.lift_snd ..

include square in
/-- Every point of the Milnor fibre maps to a generization of x in the
image of the chosen geometric member. -/
theorem mem_closure_member_of_milnorPoint (y : vanishingCyclesFibre B hX hT f x t) :
    x.hom default ∈ closure (Set.range j) := by
  let p := strictHenselizationToBase B X hX x
  let r := (fibreSnd) y
  have hz := p.base.hom.map_specializes (IsLocalRing.specializes_closedPoint r)
  have image : p r ∈ Set.range j := ⟨vanishingFibreToMember B hX hT f x t v j square y,
    congrArg (fun h : vanishingCyclesFibre B hX hT f x t ⟶ X ↦ h y)
      (vanishingFibreToMember_comp B hX hT f x t v j square)⟩
  have last : p (closedPoint ↥(etaleLocalRing B X hX x)) = x.hom default :=
    (strictHenselizationToBase_closedPoint B X hX x).trans (congrArg x.hom (Subsingleton.elim _ _))
  exact last ▸ hz.mem_closed isClosed_closure (subset_closure image)

/-- Over a base identified with its strict localization, the nearby stalk
fibre and the Stacks variety of vanishing cycles agree over the parameter fibre. -/
def nearbyVanishingFibreOverIso [Mono (tgtBase)] :
    ((Over.pullback j).mapCone (chartOverCone x.hom)).pt ≅
      Over.mk (vanishingFibreToMember B hX hT f x t v j square) := by
  let m := vanishingFibreToMember B hX hT f x t v j square
  have mv : m ≫ v = (fibreFst) := square.lift_fst ..
  have mj : m ≫ j = (fibreSnd) ≫ (srcBase) := square.lift_snd ..
  have outer : IsPullback (m ≫ v) (fibreSnd) (t.hom ≫ tgtBase) ((srcBase) ≫ f) := by
    rw [mv,← strictHenselizationSquareMap_comp B hX hT f x]
    exact IsPullback.of_isLimit (pullbackIsPullbackOfCompMono t.hom (strictMap) (tgtBase))
  have left := (IsPullback.of_right outer mj square).flip
  exact strictFibreOverIso B X hX x j ≪≫
    (Over.isoMk left.isoPullback left.isoPullback_hom_snd).symm

/-- The base monomorphism needed in the comparison is automatic at a geometric
point above the closed point of a strictly henselian local ring. -/
def nearbyVanishingFibreOverIso_of_strictlyHenselian
    {R : Type} [CommRing R] [StrictlyHenselianLocalRing R] (hS : B.Contains (Spec (.of R)))
    (π : X ⟶ Spec (.of R)) (closed : (x.map π).LiesOver (closedPoint R))
    (t : GeometricPoint (strictHenselization B _ hS (x.map π))) (v : U ⟶ t.source) (j : U ⟶ X)
    (sq : IsPullback v j (t.hom ≫ strictHenselizationToBase B _ hS (x.map π)) π) :
    ((Over.pullback j).mapCone (chartOverCone x.hom)).pt ≅
      Over.mk (vanishingFibreToMember B hX hS π x t v j sq) := by
  have := isIso_strictHenselizationToBase_of_strictlyHenselian B R hS (x.map π) closed
  exact nearbyVanishingFibreOverIso B hX hS π x t v j sq

end DimensionGrowth.EtaleBaseChange
