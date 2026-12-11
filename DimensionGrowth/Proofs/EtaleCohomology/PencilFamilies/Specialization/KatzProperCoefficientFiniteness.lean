/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BaseChange.EtaleProperConstantCohomology
public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleAdicStalkFiniteness
public import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactCoefficientFiniteness
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.ProperCohomologyExtComparison

/-! The bounded-below assertion of Stacks 0GLH on the geometric fibre
gives finiteness of the actual stalks in the Katz coefficient tower. -/
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.EtaleBaseChange
open EtaleSiteComparison EtaleSpecialization
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard

/-- The published finiteness theorem on derived compact cohomology implies
ordinary finiteness for the original small constant module on a proper scheme. -/
theorem finite_properConstant_of_stacks0GLH {k : Type} [Field k] [IsAlgClosed k] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of k)) [IsProper f] {R : Type} [CommRing R] [IsNoetherianRing R] [Finite R]
    (M : ModuleCat.{0} R) [Module.Finite R M] (m : ℕ) (hm : 0 < m) (hR : (m : R) = 0)
    (fin : CompactFinitenessBoundedBelow R) (q : ℕ) :
    Finite (Sheaf.H.{0} ((constantSheaf X.smallEtaleTopology AddCommGrpCat.{0}).obj
      ((forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}).obj M)) q) := by
  let B := BigEtaleSite.containing X
  let hX := BigEtaleSite.contains_containing X
  let S := B.obj X hX
  let j := CompactificationOf.ofProper f
  apply finite_properConstant_of_compactFiniteness f j M q B hX
  intro F hF
  exact moduleFinite_compactSingle_of_stacks0GLH fin B S f j F hF
    (fun _ ↦ isTorsionEtaleModule_of_natCast_eq_zero R m hm hR _) (q : ℤ)

/-- For a proper family and an algebraically closed geometric point, 095T
and 0GLH at the single coefficient ring ℤ/ℓ give finiteness at all precisions
and all nonnegative degrees of the original integral tower. -/
theorem finite_stalkTower_of_stacks0GLH {X Y : Scheme.{0}} (f : X ⟶ Y) [IsProper f]
    {Ω : Type} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ Y) (ℓ : ℕ) [Fact ℓ.Prime]
    (bc : CohomologyCommutesWithBaseChange.{0,0} f) (fin : CompactFinitenessBoundedBelow (ZMod ℓ))
    (q : ℕ) (a : ℕᵒᵖ) :
    Finite ((Scheme.pointSmallEtale s).sheafFiber.obj ((directImageTower ℓ f q).obj a) :
      ModuleCat.{0} ℤ_[ℓ]) := by
  have : IsProper (pullback.snd f s) := MorphismProperty.pullback_snd _ _ inferInstance
  refine finite_stalkTower_of_prime f s ℓ bc q ?_ a
  exact finite_properConstant_of_stacks0GLH (pullback.snd f s) (ModuleCat.of (ZMod ℓ) (ZMod ℓ)) ℓ
    (Fact.out : ℓ.Prime).pos (ZMod.natCast_self ℓ) fin q

end DimensionGrowth.EtaleBaseChange
