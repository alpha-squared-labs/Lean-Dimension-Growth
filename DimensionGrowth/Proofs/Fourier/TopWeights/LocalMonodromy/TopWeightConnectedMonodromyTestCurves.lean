/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ParameterSpaces.TopWeightMarkedMonodromyCurve
public import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightMonodromyCurvePropagation
public import StacksFrontier.AlgebraicGeometry.Curves.AffineLineShiftFiniteEtale

/-! The connected monodromy test curves used by the arithmetic top-weight stratum. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology
namespace DimensionGrowth
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 650000

/-- Any two closed points of a geometrically connected smooth affine
variety admit a smooth geometrically integral affine test curve that
preserves a prescribed connected finite étale cover. In relative dimension
zero the affine line over the variety itself supplies the test curve. -/
theorem hasConnectedMonodromyTestCurves_of_smoothAffine {k : Type} [Field k] [Fintype k]
    {X : Scheme.{0}} [IsAffine X] [ConnectedSpace X] (f : X ⟶ Spec (.of k)) (d : ℕ)
    [SmoothOfRelativeDimension d f]
    [ConnectedSpace (pullback f (Spec.algebraMap k (Alg k)) : Scheme.{0})]
    (s : closedPoints X) (Y : FiniteEtaleOver X) (conn : ConnectedSpace Y.left) :
    HasConnectedMonodromyTestCurves f s Y := by
  classical
  have : Smooth f := SmoothOfRelativeDimension.smooth d f
  have : IsNormal X := isNormal_of_smooth_over_field f
  have : IsIntegral X := Stacks.Chow.isIntegral_of_connectedSpace_of_smooth f
  have : IsVariety k f := {}
  have : GeometricallyIrreducible f := by
    apply ((geometricallyIrreducible_tfae_of_isSepClosure k X f (Alg k)).out 3 1).mp
    have := Stacks.Chow.isIntegral_of_connectedSpace_of_smooth (pullback.snd f (Spec.algebraMap k (Alg k)))
    infer_instance
  let g : Y.left ⟶ X := Y.hom
  have : IsFinite g := Y.prop.1
  have : Etale g := Y.prop.2
  intro v
  suffices witness : ∃ (L : Type) (_ : Field L) (_ : Finite L) (_ : Algebra k L)
      (C : Scheme.{0}) (c : C ⟶ Spec (.of L)) (u : C ⟶ X),
      IsAffine C ∧ IsVariety L c ∧ SmoothOfRelativeDimension 1 c ∧ GeometricallyIntegral c ∧ LocallyOfFiniteType u ∧
      u ≫ f = c ≫ Spec.algebraMap k L ∧ ConnectedSpace (pullback u g : Scheme.{0}) ∧
      ∃ z t : closedPoints C, u z.val = s.val ∧ u t.val = v.val by
    obtain ⟨L,_,_,_,C,c,u,aff,var,sm,gi,lft,fac,cov,z,t,hz,ht⟩ := witness
    let : Fintype L := Fintype.ofFinite _
    have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian c
    have : AlgebraicGeometry.IsNoetherian C := ⟨⟩
    have : IsIntegral C := var.toIsIntegral
    have : ConnectedSpace C := IrreducibleSpace.connectedSpace _
    have geom : IsIntegral (pullback c (Spec.algebraMap L (Alg L))) := GeometricallyIntegral.geometrically_isIntegral _ _ _
      (IsPullback.of_hasPullback c (Spec.algebraMap L (Alg L)))
    refine ⟨L,inferInstance,inferInstance,inferInstance,C,aff,inferInstance,inferInstance,c,inferInstance,inferInstance,
      inferInstance,sm,?_,u,lft,fac,?_,z,t,hz,ht⟩
    · exact IrreducibleSpace.connectedSpace _
    · exact (Scheme.homeoOfIso (pullbackSymmetry u g)).connectedSpace_iff.mp cov
  cases d with
  | succ n =>
    have dim := topologicalKrullDim_eq_of_smoothOfRelativeDimension_over_field n.succ f
    obtain ⟨L,_,_,_,C,c,u,aff,var,sm,gi,fin,fac,cov,z,t,hz,ht⟩ :=
      exists_markedMonodromyCurve n k f (by simpa only [Nat.cast_succ] using dim) s v g
    exact ⟨L,inferInstance,inferInstance,inferInstance,C,c,u,aff,var,sm,gi,inferInstance,fac,
      IrreducibleSpace.connectedSpace _,z,t,hz,ht⟩
  | zero =>
    let π := Spec.algebraMap k (Polynomial k)
    let C := pullback f π
    let u := pullback.fst f π
    let c := u ≫ f
    have : SmoothOfRelativeDimension 1 π := Stacks.GenericFiniteEtale.smoothOfRelativeDimension_specMap_polynomial k
    have : GeometricallyIrreducible π := Algebra.isGeometricallyIrreducible_polynomial k
    have : SmoothOfRelativeDimension 1 u := MorphismProperty.pullback_fst _ _ ‹SmoothOfRelativeDimension 1 π›
    have : GeometricallyIrreducible u := MorphismProperty.pullback_fst _ _ ‹GeometricallyIrreducible π›
    have : SmoothOfRelativeDimension 1 c := smoothOfRelativeDimension_comp (n:=1) (m:=0) u f
    have : Smooth u := SmoothOfRelativeDimension.smooth 1 u
    have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
    have : GeometricallyIrreducible c := GeometricallyIrreducible.comp u f
    have : IrreducibleSpace C := GeometricallyIrreducible.irreducibleSpace_of_subsingleton c
    have : ConnectedSpace C := IrreducibleSpace.connectedSpace _
    have : IsIntegral C := Stacks.Chow.isIntegral_of_connectedSpace_of_smooth c
    have : IsAffine C := isAffine_of_isAffineHom u
    have : JacobsonSpace C := LocallyOfFiniteType.jacobsonSpace c
    have : GeometricallyReduced c := geometricallyReduced_of_smooth c
    have : GeometricallyConnected u := ⟨fun _ _ y _ fst snd sq ↦ @IrreducibleSpace.connectedSpace _ _
      (GeometricallyIrreducible.geometrically_irreducibleSpace y fst snd sq)⟩
    obtain ⟨z,hz⟩ := exists_closedPoint_lift_in_range u s (u.surjective s.val)
    obtain ⟨t,ht⟩ := exists_closedPoint_lift_in_range u v (u.surjective v.val)
    exact ⟨k,inferInstance,inferInstance,inferInstance,C,c,u,inferInstance,{},inferInstance,
      GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible c,inferInstance,
      by simp [c,Spec.algebraMap],inferInstance,z,t,hz,ht⟩

end DimensionGrowth
