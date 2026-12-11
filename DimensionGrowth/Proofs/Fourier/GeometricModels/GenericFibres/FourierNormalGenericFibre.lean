/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import StacksFrontier.AlgebraicGeometry.Properties.Normal

public import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.GenericFibre
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.GenericResidueField
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.StalkEquivalence.FieldFiber
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.FiniteEtaleCover
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.IrreducibleSeparableClosure

/-! Geometric irreducibility on a dense open of a family with normal integral
source and geometrically connected fibres. The generic fibre has the same
local rings as the source. Finite separable extension on this fibre gives a
connected finite étale cover, hence an integral scheme. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- An integral normal scheme over a field that is geometrically connected
is geometrically irreducible. Finite separable tests suffice in every characteristic. -/
theorem fourierNormalGeometricallyConnected_irreducible {k : Type} [Field k] {X : Scheme.{0}}
    [IsIntegral X] [IsNormal X] (p : X ⟶ Spec (.of k)) [GeometricallyConnected p] :
    GeometricallyIrreducible p := by
  apply ((geometricallyIrreducible_tfae_of_isSepClosure k X p (SeparableClosure k)).out 1 2).mpr
  intro L _ _ _ _
  let s := Spec.map (CommRingCat.ofHom (algebraMap k L))
  have : IsFinite s := (IsFinite.SpecMap_iff _).2 ((RingHom.finite_algebraMap).2 inferInstance)
  have : Etale s := etale_specMap_algebraMap_of_finite_separable k L
  have : ConnectedSpace (pullback p s : Scheme.{0}) :=
    GeometricallyConnected.geometrically_connectedSpace _ _ _ (.of_hasPullback p s)
  have : IsIntegral (pullback p s : Scheme.{0}) := isIntegral_of_finite_etale_connected (pullback.fst p s)
  exact inferInstanceAs (IrreducibleSpace (pullback p s : Scheme.{0}))

/-- The generic fibre of a geometrically connected dominant morphism from a
normal integral source to an integral base is geometrically irreducible. -/
theorem fourierNormalFamily_genericIrreducible {X S : Scheme.{0}} [IsIntegral X] [IsNormal X]
    [IsIntegral S] (g : X ⟶ S) [IsDominant g] [GeometricallyConnected g] :
    GeometricallyIrreducible (g.fiberToSpecResidueField (genericPoint S)) := by
  let η := genericPoint S
  let i := g.fiberι η
  have : IsNormal (g.fiber η) := by
    apply (isNormal_iff_stalk_normal _).mpr
    intro x
    have : IsIso (i.stalkMap x) := isIso_stalkMap_fiberι_genericPoint' g x
    let e := (asIso (i.stalkMap x)).commRingCatIsoToRingEquiv
    have : IsIntegrallyClosed (X.presheaf.stalk (i x)) := IsNormal.stalk_normal _
    have : IsDomain ((g.fiber η).presheaf.stalk x) := Function.Injective.isDomain e.symm e.symm.injective
    exact ⟨inferInstance, IsIntegrallyClosed.of_equiv e⟩
  exact fourierNormalGeometricallyConnected_irreducible (g.fiberToSpecResidueField η)

/-- Geometrically irreducible fibres on a nonempty Zariski open, as required
by the induction on a Stein pencil. -/
theorem fourierNormalFamily_irreducibleOpen {X S : Scheme.{0}} [IsIntegral X] [IsNormal X] [IsIntegral S]
    (g : X ⟶ S) [IsDominant g] [GeometricallyConnected g] [LocallyOfFiniteType g] [QuasiCompact g] :
    ∃ U : S.Opens, Nonempty U ∧ GeometricallyIrreducible (g ∣_ U) :=
  geometricallyIrreducibleAfterShrinking g inferInstance inferInstance inferInstance
    (genericPoint S) (by simpa using genericPoint_spec S) (fourierNormalFamily_genericIrreducible g)

end DimensionGrowth
