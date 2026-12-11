/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightMonodromyTower
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.FrobeniusElementBaseChange

/-! The arithmetic monodromy tower recovers the actual geometric Frobenius
of each finite field of evaluation. At a closed point this is the usual
geometric Frobenius family, with its prescribed path and inverse convention. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Frobenius Stacks.EtaleCohomology
namespace DimensionGrowth.Deligne
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

variable {R : Type} [CommRing R] {X : Scheme.{0}} [ConnectedSpace X] (x : GeometricPoint X)
    (F : ℕᵒᵖ ⥤ Sheaf X.smallEtaleTopology (ModuleCat.{1} R))

section FiniteField
variable {k Ω : Type} [Field k] [Fintype k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
    (p q : ℕ) [Fact p.Prime] [CharP Ω p] (card : Fintype.card k = p ^ q)
    (s : Spec (.of k) ⟶ X)
    (t : finiteEtaleFiberFunctor (rationalGeometricPoint Ω s) ≅ finiteEtaleFiberFunctor x)
local notation "a" => galoisPointHom Ω (arithmeticFrobenius k Ω p q card).symm s
local notation "g" => (rationalGeometricPoint Ω s).sourceAutElement
  (specRingEquivIso (arithmeticFrobenius k Ω p q card).symm.toRingEquiv).asIso (a).comm

/-- The element of the arithmetic fundamental group at a finite-field
parameter obtained from the inverse field Frobenius along the given path. -/
@[expose] def parameterFrobeniusElement : EtaleFundamentalGroup X x :=
  etaleFundamentalGroupMulEquiv t (g)

/-- Over a finite field of any degree, the action on the full tower of
germs is the geometric Frobenius of the actual sheaves. -/
theorem arithmeticMonodromyTower_parameterFrobenius :
    ((arithmeticMonodromyTower x F).ρ (parameterFrobeniusElement x p q card s t)).asHom ≫
        arithmeticMonodromyTowerToStalk x F t =
      arithmeticMonodromyTowerToStalk x F t ≫
        Functor.whiskerLeft F (geometricFrobeniusStalkFunctor (ModuleCat.{1} R) Ω p q card s) := by
  apply arithmeticMonodromyTower_sourceAut x F t (a) (g)
  ext
  rfl
end FiniteField

variable {k : Type} [Field k] [Finite k] (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (y : closedPoints X)
local notation "t₀" => (nonempty_finiteEtaleFiberFunctorIso X (geometricPointAt X y.val) x).some

/-- The closed-point element uses the same path and geometric Frobenius
as the family in the arithmetic representation statements. -/
theorem arithmeticMonodromyTower_closedFrobenius :
    letI := finite_residueField f y.val y.property
    ((arithmeticMonodromyTower x F).ρ (geometricFrobeniusFamily f x y)).asHom ≫
        arithmeticMonodromyTowerToStalk x F (t₀) =
      arithmeticMonodromyTowerToStalk x F (t₀) ≫
        Functor.whiskerLeft F (frobeniusStalkFunctor (ModuleCat.{1} R) X y.val) := by
  let := finite_residueField f y.val y.property
  let t := (t₀)
  have eqn : etaleFundamentalGroupMulEquiv t (frobeniusDataOfPath x y t).localElement⁻¹ =
      geometricFrobeniusFamily f x y := MulEquiv.map_inv _ _
  rw [← eqn]
  exact arithmeticMonodromyTower_sourceAut x F t (frobeniusPointHom X y.val)
    _ (inv_localElement_hom x y t)

end DimensionGrowth.Deligne
