/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.Stratification.TopWeightDenseOpenRestriction

/-! Restriction of an actual Frobenius-real companion to an open. -/
public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology Matrix
namespace DimensionGrowth
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Fintype k] {X : Scheme.{0}} [ConnectedSpace X]
  (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : GeometricPoint X)
  {r : ℕ} (ι : ℚ_[2] →+* ℂ) (ρ : EtaleFundamentalGroup X x →* GL (Fin r) ℚ_[2])

local notation "pull" V:arg u:arg P:arg => (etaleFundamentalGroupMulEquiv (P)).toMonoidHom.comp
  (etaleFundamentalGroupMap (V).ι (u)).toMonoidHom

/-- For an open immersion the relative residue degree is one, so the
given companion has the same real Frobenius polynomial on the open. -/
theorem iotaRealizable_restrictOpen (real : IsIotaRealizable f x ι ρ)
    (V : X.Opens) [ConnectedSpace V.toScheme] (u : GeometricPoint V.toScheme)
    (P : finiteEtaleFiberFunctor (u.map V.ι) ≅ finiteEtaleFiberFunctor x) :
    IsIotaRealizable (V.ι ≫ f) u ι (ρ.comp (pull V u P)) := by
  obtain ⟨m,τ,ct,roots⟩ := real
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  refine ⟨m,τ.comp (pull V u P),ct.comp ((continuous_etaleFundamentalGroupMulEquiv P).comp
    (etaleFundamentalGroupMap V.ι u).continuous),?_⟩
  intro a j
  have closed := V.ι.closedPoints_subset_preimage_closedPoints a.property
  have e : residueFieldMapDegree V.ι a = 1 := by
    let := (V.ι.residueFieldMap a.val).hom.toAlgebra
    exact Module.finrank_of_bijective_algebraMap (ConcreteCategory.bijective_of_isIso (V.ι.residueFieldMap a.val))
  rw [coefficientCharpoly_pullback_pow f (V.ι ≫ f) V.ι x u P ρ a closed,
    coefficientCharpoly_pullback_pow f (V.ι ≫ f) V.ι x u P τ a closed,e,pow_one,pow_one]
  exact roots _ j

/-- A global companion on an affine base realizes the dense-open condition. -/
theorem denseOpenIotaRealizable_of_global [IsAffine X] (real : IsIotaRealizable f x ι ρ) :
    DenseOpenIotaRealizable f x ι ρ := by
  let V : X.Opens := ⊤
  have conn : ConnectedSpace V.toScheme := X.topIso.hom.homeomorph.connectedSpace_iff.mpr inferInstance
  let u := x.map X.topIso.inv
  let P := (nonempty_finiteEtaleFiberFunctorIso X (u.map V.ι) x).some
  exact ⟨V,isAffineOpen_top X,conn.toNonempty,conn,u,P,iotaRealizable_restrictOpen f x ι ρ real V u P⟩

end DimensionGrowth
