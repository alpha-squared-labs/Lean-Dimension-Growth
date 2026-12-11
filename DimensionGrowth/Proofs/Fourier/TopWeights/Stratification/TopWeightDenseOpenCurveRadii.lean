/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.CurveFamilies.TopWeightCurveMeetingOpen
public import DimensionGrowth.Proofs.Fourier.TopWeights.CurveFamilies.TopWeightCurvePullbackRadii

/-! Comparing individual closed points of a smooth affine stratum with
curves on which its specified arithmetic representation is generically pure. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Matrix Stacks.EtaleCohomology Stacks.Frobenius
namespace DimensionGrowth
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

/-- All roots of this closed-point Frobenius have the radius prescribed
by the real half-weight w. -/
@[expose] def coefficientRootRadiusAt {k : Type} [Field k] [Fintype k] {X : Scheme.{0}}
    [ConnectedSpace X] (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : GeometricPoint X)
    {E : Type} [Field E] {r : ℕ} (σ : EtaleFundamentalGroup X x →* GL (Fin r) E)
    (θ : E →+* ℂ) (w : ℝ) (v : closedPoints X) : Prop :=
  ∀ z, ((σ (geometricFrobeniusFamily f x v)).val.charpoly.map θ).IsRoot z →
    ‖z‖ = ((Fintype.card k : ℝ)^w)^residueDegree f v.val

local notation "π" g:arg y:arg P:arg => (etaleFundamentalGroupMulEquiv (P)).toMonoidHom.comp
  (etaleFundamentalGroupMap (g) (y)).toMonoidHom

/-- A dense-open purity bound pulls back to a nonempty affine open of a
smooth test curve. Purity at the second marked point of that single curve
is equivalent to purity at the prescribed point of the original stratum. -/
theorem exists_testCurve_comparing_denseOpenRadii {k : Type} [Field k] [Fintype k]
    {X : Scheme.{0}} [IsAffine X] [ConnectedSpace X] (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (d : ℕ)
    [SmoothOfRelativeDimension d f] [ConnectedSpace (pullback f (Spec.algebraMap k (Alg k)) : Scheme.{0})]
    (U : X.Opens) (ne : (U : Set X).Nonempty) (x : GeometricPoint X) {E : Type} [Field E] {r : ℕ}
    (σ : EtaleFundamentalGroup X x →* GL (Fin r) E) (θ : E →+* ℂ) (w : ℝ)
    (onOpen : ∀ u : closedPoints X, u.val ∈ U → coefficientRootRadiusAt f x σ θ w u) (v : closedPoints X) :
    ∃ (L : Type) (_ : Field L) (_ : Fintype L) (_ : Algebra k L) (C : Scheme.{0})
      (_ : IsAffine C) (_ : IsNoetherian C) (_ : ConnectedSpace C) (c : C ⟶ Spec (.of L))
      (_ : LocallyOfFiniteType c) (_ : QuasiCompact c) (_ : IsSeparated c) (_ : SmoothOfRelativeDimension 1 c)
      (_ : ConnectedSpace (pullback c (Spec.algebraMap L (Alg L)) : Scheme.{0}))
      (g : C ⟶ X) (_ : LocallyOfFiniteType g) (y : GeometricPoint C)
      (P : finiteEtaleFiberFunctor (y.map g) ≅ finiteEtaleFiberFunctor x)
      (a b : closedPoints C) (V : C.Opens),
      g ≫ f = c ≫ Spec.algebraMap k L ∧ IsAffineOpen V ∧ a.val ∈ V ∧ V ≤ g ⁻¹ᵁ U ∧ g b.val = v.val ∧
      (∀ u : closedPoints C, u.val ∈ V → coefficientRootRadiusAt c y (σ.comp (π g y P)) θ w u) ∧
      (coefficientRootRadiusAt c y (σ.comp (π g y P)) θ w b ↔ coefficientRootRadiusAt f x σ θ w v) := by
  obtain ⟨L,_,_,_,C,aff,noeth,conn,c,ft,qc,sep,sm,geom,g,gft,fac,a,b,V,affV,atV,inside,image⟩ :=
    exists_smoothAffineCurve_throughPoint_meetingOpen f d U ne v
  let y := geometricPointAt C a.val
  let P := (nonempty_finiteEtaleFiberFunctorIso X (y.map g) x).some
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  have closed (u : closedPoints C) := g.closedPoints_subset_preimage_closedPoints u.property
  refine ⟨L,inferInstance,inferInstance,inferInstance,C,aff,noeth,conn,c,ft,qc,sep,sm,geom,g,gft,y,P,a,b,V,
    fac,affV,atV,inside,image,fun u hu ↦ ?_,?_⟩
  · exact (coefficientRootRadius_pullback_iff f c g x y P σ θ u (closed u) w).mpr
      (onOpen ⟨_,closed u⟩ (inside hu))
  · have atImage : (⟨g b.val,closed b⟩ : closedPoints X) = v := Subtype.ext image
    rw [← atImage]
    exact coefficientRootRadius_pullback_iff f c g x y P σ θ b (closed b) w

end DimensionGrowth
