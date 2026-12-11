/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightMonodromyTowerFrobenius
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-! Arithmetic action after the inverse limit of the given precision tower
and extension from the coefficient order to a field. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Frobenius Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 480000
attribute [local instance] ModuleCat.hasLimitsOfSize
attribute [local instance 2100] IrreducibleSpace.connectedSpace

variable {R L : Type} [CommRing R] [Field L] (c : R →+* L)
    {X : Scheme.{0}} [ConnectedSpace X] (x : GeometricPoint X)
    (F : ℕᵒᵖ ⥤ Sheaf X.smallEtaleTopology (ModuleCat.{1} R))
local notation "limₘ" => (lim : (ℕᵒᵖ ⥤ ModuleCat.{1} R) ⥤ ModuleCat.{1} R)
local notation "extₘ" => ModuleCat.extendScalars.{0,0,1} c

/-- The integral action is the limit of the compatible actions on the
individual finite-precision stalks. -/
@[expose] def arithmeticMonodromyLimit : Action (ModuleCat.{1} R) (EtaleFundamentalGroup X x) :=
  ((limₘ).mapAction _).obj (arithmeticMonodromyTower x F)

/-- Projection to every original precision of the tower is equivariant. -/
theorem arithmeticMonodromyLimit_projection (g : EtaleFundamentalGroup X x) (m : ℕᵒᵖ) :
    ((arithmeticMonodromyLimit x F).ρ g).asHom ≫ limit.π (arithmeticMonodromyTower x F).V m =
      limit.π (arithmeticMonodromyTower x F).V m ≫ ((arithmeticMonodromyTower x F).ρ g).asHom.app m :=
  limMap_π _ _

/-- The field-valued arithmetic representation obtained by first taking the
inverse limit in the integral order and then extending scalars. -/
@[expose] def arithmeticMonodromyFraction : Action (ModuleCat.{1} L) (EtaleFundamentalGroup X x) :=
  ((extₘ).mapAction _).obj (arithmeticMonodromyLimit x F)

section Comparison
variable {Z : Scheme.{0}} [IrreducibleSpace Z] (hZ : IsGeometricallyUnibranch Z)
    (z : GeometricPoint Z) (U : ℕᵒᵖ ⥤ Sheaf Z.smallEtaleTopology (ModuleCat.{1} R))
local instance (W : Z.Etale) : HasSheafify (Z.smallEtaleTopology.over W) (ModuleCat.{1} R) :=
  Stacks.ConstantSheaf.hasSheafify_over_moduleCat.{1,0,0,1} Z.smallEtaleTopology R W
variable (hU : ∀ m, Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant R Z.smallEtaleTopology (U.obj m))
local notation "rat" => (limₘ) ⋙ (extₘ)

include hZ hU in
/-- At a finite-field evaluation, the fraction-field representation recovers
the Frobenius of the actual small étale stalk after limit and extension. -/
theorem arithmeticMonodromyFraction_parameterFrobenius {k Ω : Type} [Field k] [Fintype k]
    [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] (p q : ℕ) [Fact p.Prime] [CharP Ω p]
    (card : Fintype.card k = p^q) (s : Spec (.of k) ⟶ Z)
    (t : finiteEtaleFiberFunctor (rationalGeometricPoint Ω s) ≅ finiteEtaleFiberFunctor z) :
    ∃ e : (arithmeticMonodromyFraction c z U).V ≅
        (rat).obj (U ⋙ (Scheme.pointSmallEtale (rationalGeometricPoint Ω s).hom).sheafFiber),
      ((arithmeticMonodromyFraction c z U).ρ (parameterFrobeniusElement z p q card s t)).asHom ≫ e.hom =
        e.hom ≫ (rat).map (Functor.whiskerLeft U
          (geometricFrobeniusStalkFunctor (ModuleCat.{1} R) Ω p q card s)) := by
  have := isIso_arithmeticMonodromyTowerToStalk hZ z U hU t
  refine ⟨(rat).mapIso (asIso (arithmeticMonodromyTowerToStalk z U t)),?_⟩
  exact ((rat).map_comp _ _).symm.trans (((rat).congr_map
    (arithmeticMonodromyTower_parameterFrobenius z U p q card s t)).trans ((rat).map_comp _ _))

include hZ hU in
/-- At every closed point of a parameter scheme over a finite field the
representation acts by the whole geometric Frobenius of the original stalk. -/
theorem arithmeticMonodromyFraction_closedFrobenius {k : Type} [Field k] [Finite k]
    (f : Z ⟶ Spec (.of k)) [LocallyOfFiniteType f] (y : closedPoints Z) :
    letI := finite_residueField f y.val y.property
    ∃ e : (arithmeticMonodromyFraction c z U).V ≅
        (rat).obj (U ⋙ (Scheme.pointSmallEtale (geometricPointAt Z y.val).hom).sheafFiber),
      ((arithmeticMonodromyFraction c z U).ρ (geometricFrobeniusFamily f z y)).asHom ≫ e.hom =
        e.hom ≫ (rat).map (Functor.whiskerLeft U (frobeniusStalkFunctor (ModuleCat.{1} R) Z y.val)) := by
  let t := (nonempty_finiteEtaleFiberFunctorIso Z (geometricPointAt Z y.val) z).some
  have := isIso_arithmeticMonodromyTowerToStalk hZ z U hU t
  refine ⟨(rat).mapIso (asIso (arithmeticMonodromyTowerToStalk z U t)),?_⟩
  exact ((rat).map_comp _ _).symm.trans (((rat).congr_map
    (arithmeticMonodromyTower_closedFrobenius z U f y)).trans ((rat).map_comp _ _))
end Comparison
end DimensionGrowth.Deligne
