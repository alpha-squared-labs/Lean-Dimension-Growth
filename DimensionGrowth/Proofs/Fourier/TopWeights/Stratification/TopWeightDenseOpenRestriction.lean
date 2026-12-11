/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightDenseOpenMonodromyBlocks
public import DimensionGrowth.Proofs.Fourier.TopWeights.LocalMonodromy.TopWeightConnectedMonodromyTestCurves
public import DimensionGrowth.Proofs.Fourier.TopWeights.CurveFamilies.TopWeightCurvePullbackRadii

/-! Geometry and Frobenius at points of a nonempty open of a smooth
geometrically connected variety over a finite field. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Matrix Stacks.EtaleCohomology
namespace DimensionGrowth
attribute [local instance] IrreducibleSpace.connectedSpace
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

variable {k : Type} [Field k] [Fintype k] {X : Scheme.{0}} [ConnectedSpace X]
  (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : GeometricPoint X)
local notation "pull" V:arg u:arg P:arg => (etaleFundamentalGroupMulEquiv (P)).toMonoidHom.comp
  (etaleFundamentalGroupMap (V).ι (u)).toMonoidHom

/-- A single real companion after restricting to one nonempty affine
open. Its degree, the open and the base point may depend on the row. -/
@[expose] def DenseOpenIotaRealizable {r : ℕ} (ι : ℚ_[2] →+* ℂ)
    (ρ : EtaleFundamentalGroup X x →* GL (Fin r) ℚ_[2]) : Prop :=
  ∃ (V : X.Opens) (_ : IsAffineOpen V) (_ : Nonempty V) (_ : ConnectedSpace V.toScheme)
    (u : GeometricPoint V.toScheme) (P : finiteEtaleFiberFunctor (u.map V.ι) ≅ finiteEtaleFiberFunctor x),
    IsIotaRealizable (V.ι ≫ f) u ι (ρ.comp (pull V u P))

omit [Fintype k] [ConnectedSpace X] [LocallyOfFiniteType f] in
/-- The geometric fibre of each nonempty open remains connected. -/
theorem smoothOpen_geometricConnected (d : ℕ) [SmoothOfRelativeDimension d f]
    [ConnectedSpace (pullback f (Spec.algebraMap k (Alg k)) : Scheme.{0})]
    (V : X.Opens) [Nonempty V] :
    ConnectedSpace (pullback (V.ι ≫ f) (Spec.algebraMap k (Alg k)) : Scheme.{0}) := by
  let b := Spec.algebraMap k (Alg k)
  have : Smooth f := SmoothOfRelativeDimension.smooth d f
  have : IsIntegral (pullback f b) :=
    Stacks.Chow.isIntegral_of_connectedSpace_of_smooth (pullback.snd f b)
  have : Surjective (pullback.fst f b) := inferInstanceAs (Surjective (pullback.fst f (Spec.algebraMap k (Alg k))))
  have : Nonempty (pullback V.ι (pullback.fst f b) : Scheme.{0}) := by
    obtain ⟨t⟩ := ‹Nonempty V›
    obtain ⟨z,-⟩ := (pullback.fst V.ι (pullback.fst f b)).surjective t
    exact ⟨z⟩
  have : IsIntegral (pullback V.ι (pullback.fst f b)) := isIntegral_of_isOpenImmersion (pullback.snd V.ι (pullback.fst f b))
  have : IrreducibleSpace (pullback (V.ι ≫ f) b : Scheme.{0}) := irreducibleCover_comp V.ι f b inferInstance
  exact IrreducibleSpace.connectedSpace _

variable (V : X.Opens) [ConnectedSpace V.toScheme] (u : GeometricPoint V.toScheme)
  (P : finiteEtaleFiberFunctor (u.map V.ι) ≅ finiteEtaleFiberFunctor x)

/-- Purity on the open representation, expressed at the same closed
points as roots of the original representation. -/
theorem denseOpen_radiusAtImage {E : Type} [Field E] {r : ℕ}
    (σ : EtaleFundamentalGroup X x →* GL (Fin r) E) (θ : E →+* ℂ) (β : ℝ) (pos : 0 < β)
    (radii : ∀ a z, (((σ.comp (pull V u P)) (geometricFrobeniusFamily (V.ι ≫ f) u a)).val.charpoly.map θ).IsRoot z →
      ‖z‖ = β^residueDegree (V.ι ≫ f) a.val)
    (y : closedPoints X) (mem : y.val ∈ V) (z : ℂ) (hz : ((σ (geometricFrobeniusFamily f x y)).val.charpoly.map θ).IsRoot z) :
    ‖z‖ = β^residueDegree f y.val := by
  let v : V.toScheme := ⟨y.val,mem⟩
  have hy : IsClosed ({y.val} : Set X) := y.property
  have closed : IsClosed ({v} : Set V.toScheme) := by
    have h : (V.ι) ⁻¹' ({y.val} : Set X) = {v} := by
      ext t
      change (t.val = v.val) ↔ t = v
      exact ⟨Subtype.ext,congrArg Subtype.val⟩
    rw [←h]
    exact hy.preimage V.ι.continuous
  let a : closedPoints V.toScheme := ⟨v,closed⟩
  have : Finite (V.toScheme.residueField a.val) := finite_residueField (V.ι ≫ f) a.val closed
  have root := coefficientRoot_pullback_pow f (V.ι ≫ f) V.ι x u P σ θ a y.property z hz
  have degrees := residueDegree_pullback_mul f (V.ι ≫ f) V.ι a y.property
  rw [Module.finrank_self,one_mul] at degrees
  apply (pow_left_inj₀ (norm_nonneg _) (pow_nonneg pos.le _) (residueFieldMapDegree_ne_zero V.ι a)).mp
  rw [← norm_pow,radii a _ root,←pow_mul]
  exact congrArg (β ^ ·) degrees.symm

end DimensionGrowth
