/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightNormalMonodromySection

/-! Iterated marked arithmetic sections through two prescribed closed points. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace DimensionGrowth
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 700000

/-- On a positive-dimensional normal geometrically irreducible affine
variety, iterated normal sections give a smooth geometrically integral
affine test curve through any two closed points on which a prescribed
connected finite étale cover remains irreducible. -/
theorem exists_markedMonodromyCurve (n : ℕ) (k : Type) [Field k] [Finite k] {X : Scheme.{0}}
    [IsAffine X] [IsNormal X] (f : X ⟶ Spec (.of k)) [IsVariety k f] [GeometricallyIrreducible f]
    (dim : topologicalKrullDim X = (n : WithBot ℕ∞) + 1) (x v : closedPoints X)
    {Y : Scheme.{0}} [ConnectedSpace Y] (g : Y ⟶ X) [IsFinite g] [Etale g] :
    ∃ (L : Type) (_ : Field L) (_ : Finite L) (_ : Algebra k L)
      (C : Scheme.{0}) (c : C ⟶ Spec (.of L)) (u : C ⟶ X),
      IsAffine C ∧ IsVariety L c ∧ SmoothOfRelativeDimension 1 c ∧ GeometricallyIntegral c ∧ IsFinite u ∧
      u ≫ f = c ≫ Spec.algebraMap k L ∧ IrreducibleSpace (pullback u g : Scheme.{0}) ∧
      ∃ s t : closedPoints C, u s.val = x.val ∧ u t.val = v.val := by
  classical
  induction n generalizing k X Y with
  | zero =>
    have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
    have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (g ≫ f)
    have : IsNormal Y := isNormal_of_etale g
    have d : topologicalKrullDim X = 1 := by simpa using dim
    have : IsCurve k f := { topologicalKrullDim_eq_one := d }
    have : Smooth f := smooth_of_isRegular_over_perfectField f (isRegular_of_isNormal_of_topologicalKrullDim_le_one X d.le)
    have : GeometricallyReduced f := geometricallyReduced_of_smooth f
    have : IrreducibleSpace Y := irreducible_normalConnectedCover Y
    refine ⟨k,inferInstance,inferInstance,inferInstance,X,f,𝟙 X,inferInstance,inferInstance,
      Stacks.RigidifiedPicard.smoothOfRelativeDimension_one_of_isCurve k f,
      GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible f,inferInstance,?_,?_,x,v,rfl,rfl⟩
    · simp [Spec.algebraMap]
    · exact (pullback.snd (𝟙 X) g).homeomorph.irreducibleSpace_iff.mpr inferInstance
  | succ n ih =>
    have : IsNormal Y := isNormal_of_etale g
    have large : 2 ≤ topologicalKrullDim X := by
      rw [dim,←Nat.cast_one (R:=WithBot ℕ∞),←Nat.cast_add]
      exact_mod_cast (show 2 ≤ n.succ + 1 by omega)
    obtain ⟨K,_,_,_,W,c,u,aff,var,norm,geo,fin,fac,dW,irr,z,t,hz,ht⟩ :=
      exists_normalMarkedMonodromySection k f large x v g
    have dw : topologicalKrullDim W = (n : WithBot ℕ∞) + 1 :=
      ENat.WithBot.add_one_cancel.mp (by simpa only [Nat.cast_succ] using dW.trans dim)
    let b := pullback.fst u g
    have : Etale b := MorphismProperty.pullback_fst _ _ ‹Etale g›
    have : IsFinite b := MorphismProperty.pullback_fst _ _ ‹IsFinite g›
    have : ConnectedSpace (pullback u g : Scheme.{0}) := IrreducibleSpace.connectedSpace _
    obtain ⟨L,_,_,_,C,d,q,affC,varC,sm,gi,fq,facQ,cov,s,t',hs,ht'⟩ := ih K c dw z t b
    let : Algebra k L := ((algebraMap K L).comp (algebraMap k K)).toAlgebra
    refine ⟨L,inferInstance,inferInstance,inferInstance,C,d,q ≫ u,affC,varC,sm,gi,inferInstance,?_,
      irreducibleCover_comp q u g cov,s,t',?_,?_⟩
    · rw [Category.assoc,fac,←Category.assoc,facQ,Category.assoc]
      exact d ≫= (Spec.map_comp _ _).symm
    · exact (congrArg u hs).trans hz
    · exact (congrArg u ht').trans ht

end DimensionGrowth
