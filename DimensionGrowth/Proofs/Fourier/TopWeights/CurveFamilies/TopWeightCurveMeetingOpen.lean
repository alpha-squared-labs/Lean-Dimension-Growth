/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightConnectedMonodromyTestCurves

/-! A smooth affine test curve through a prescribed closed point can meet
a given nonempty open in an affine open of the curve. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.EtaleCohomology
namespace DimensionGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 450000

/-- The affine open V meets the prescribed open after pullback. The
second marked closed point maps to y, including when y is outside U. -/
theorem exists_smoothAffineCurve_throughPoint_meetingOpen {k : Type} [Field k] [Fintype k]
    {X : Scheme.{0}} [IsAffine X] [ConnectedSpace X] (f : X ⟶ Spec (.of k)) (d : ℕ)
    [SmoothOfRelativeDimension d f] [ConnectedSpace (pullback f (Spec.algebraMap k (Alg k)) : Scheme.{0})]
    (U : X.Opens) (ne : (U : Set X).Nonempty) (y : closedPoints X) :
    ∃ (L : Type) (_ : Field L) (_ : Fintype L) (_ : Algebra k L) (C : Scheme.{0})
      (_ : IsAffine C) (_ : IsNoetherian C) (_ : ConnectedSpace C) (c : C ⟶ Spec (.of L))
      (_ : LocallyOfFiniteType c) (_ : QuasiCompact c) (_ : IsSeparated c) (_ : SmoothOfRelativeDimension 1 c)
      (_ : ConnectedSpace (pullback c (Spec.algebraMap L (Alg L)) : Scheme.{0}))
      (g : C ⟶ X) (_ : LocallyOfFiniteType g), g ≫ f = c ≫ Spec.algebraMap k L ∧
      ∃ (a b : closedPoints C) (V : C.Opens), IsAffineOpen V ∧ a.val ∈ V ∧ V ≤ g ⁻¹ᵁ U ∧ g b.val = y.val := by
  have : Smooth f := SmoothOfRelativeDimension.smooth d f
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  obtain ⟨u,hu,closed⟩ := nonempty_inter_closedPoints ne U.isOpen.isLocallyClosed
  let star := finiteEtaleOverTerminal X
  have conn : ConnectedSpace star.left := inferInstanceAs (ConnectedSpace X)
  obtain ⟨L,_,_,_,C,aff,noeth,connC,c,ft,qc,sep,sm,geo,g,gft,fac,_,a,b,ha,hb⟩ :=
    hasConnectedMonodromyTestCurves_of_smoothAffine f d ⟨u,closed⟩ star conn y
  have atOpen : a.val ∈ g ⁻¹ᵁ U := (congrArg (fun z : X ↦ z ∈ (U : Set X)) ha).mpr hu
  obtain ⟨V,affV,av,le⟩ := exists_isAffineOpen_mem_and_subset atOpen
  exact ⟨L,inferInstance,inferInstance,inferInstance,C,aff,noeth,connC,c,ft,qc,sep,sm,geo,g,gft,fac,a,b,V,affV,av,le,hb⟩

end DimensionGrowth
