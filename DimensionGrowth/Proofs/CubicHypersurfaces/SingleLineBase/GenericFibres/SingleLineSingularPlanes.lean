/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineBaseDifferential
public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.CubicSingularComponentBound
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineSingularPlanes
import all DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldHessianIncidence
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryEndpointModels
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricSingular

/-! The singular cone of the entire single-line family in `Claim.singleLineSmallFibers` has the
same dimension as the space of free coefficients, with all original
vertex directions included. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)] {f n : ℕ}

/-- The zero-output stratum of Jacobian rank g has dimension at most g. -/
theorem NormalForms.singleLine_zeroRankStrata (M : NormalForms k 4 f) (line : singleLine M.base)
    (gen : M.genericallyFinite) (small : ∀ y≠0,affineDim (M.fiber y)≤1) (g : ℕ) :
    dimAtMost {x | M.mapValue x=0 ∧ (jacobian M.outputs x).rank=g} g := by
  classical
  obtain ⟨U,dim,zero⟩ := normalForms_singleLine_zeroFiber M line
  have base (x) : M.mapValue x=0 ↔ x∈U := Set.ext_iff.mp zero x
  obtain ⟨D,marked⟩ := quaternaryBaseFrame_marked M U dim fun x hx ↦ (base x).mpr hx
  obtain ⟨E,_,ranks⟩ := D.baseJacobian_strata gen (fun x z ↦ (base _).trans (marked x z)) small
  by_cases nil : g=0
  · subst g
    apply dimAtMost_zero_of_finite
    apply (Set.finite_singleton 0).subset
    rintro t ⟨eq,low⟩
    obtain ⟨⟨x,z⟩,rfl⟩ := D.source.surjective t
    have hx := (marked x z).mp ((base _).mp eq)
    subst x
    have hz : z=0 := by by_contra active;have := (ranks z).2.1 active;omega
    subst z
    exact D.source.map_zero
  by_cases one : g=1
  · subst g
    let L := D.source.toLinearMap.comp (LinearMap.inr k (Vec k 2) (Vec k 2))
    let ray (p : E) : Set (Vec k 4) := p.val.submodule.map L
    have bound (p : E) : dimAtMost (ray p) (1:ℕ) := by
      let W := p.val.submodule.map L
      have cap : finrank k W≤1 := (Submodule.finrank_map_le L p.val.submodule).trans_eq p.val.finrank_submodule
      exact dimAtMost_of_affineDim_le (d:=1) (W:Set (Vec k 4)) ((subspace_affineDim W).le.trans (by exact_mod_cast cap))
    apply dimAtMost_subset (T:=⋃ p,ray p) _ (finiteUnion_dim ray bound)
    rintro t ⟨eq,low⟩
    obtain ⟨⟨x,z⟩,rfl⟩ := D.source.surjective t
    have hx := (marked x z).mp ((base _).mp eq)
    subst x
    by_contra outside
    have off (p) (hp : p∈E) : z∉p.submodule := fun hz ↦ outside
      (Set.mem_iUnion.mpr ⟨⟨p,hp⟩,show D.source (0,z)∈ray ⟨p,hp⟩ from ⟨z,hz,rfl⟩⟩)
    have := (ranks z).2.2 off
    omega
  apply dimAtMost_of_affineDim_le
  have le := affineDim_mono (show {x | M.mapValue x=0 ∧ (jacobian M.outputs x).rank=g}⊆(U : Set _) from
    fun _ hx ↦ (base _).mp hx.1)
  rw [subspace_affineDim,dim] at le
  exact le.trans (by exact_mod_cast (show 2≤g by omega))

/-- The original vector singular cone has codimension four over every
algebraically closed field of characteristic different from two. -/
theorem NormalForms.singleLine_singularDimension {F : Poly k n} (M : NormalForms k 4 f) (model : M.hasModel F)
    (line : singleLine M.base) (gen : M.genericallyFinite) (small : ∀ y≠0,affineDim (M.fiber y)≤1) :
    affineDim (singularCone F)=(n-4:ℕ) :=
  M.singularDimension_of_baseRank model (M.singleLine_zeroRankStrata line gen small)

/-- Each largest linear space in the singular cone is one of its actual
maximal geometric components. -/
theorem NormalForms.singleLine_singularPlane_component {F : Poly k n} (M : NormalForms k 4 f)
    (model : M.hasModel F) (line : singleLine M.base) (gen : M.genericallyFinite)
    (small : ∀ y≠0,affineDim (M.fiber y)≤1) (hf : 1≤f)
    (U : Submodule k (Vec k n)) (rank : finrank k U=n-4) (inside : (U:Set _)⊆singularCone F) :
    maxSingularComponent F (U:Set _) := by
  obtain ⟨L,sur,values⟩ := model
  have size : f+4≤n := by simpa [finrank_prod] using LinearMap.finrank_le_finrank_of_surjective sur
  have dim := M.singleLine_singularDimension ⟨L,sur,values⟩ line gen small
  have pos : finrank k U=(n-5)+1 := by omega
  exact ⟨⟨subspace_zeroLocus U,fun a x hx ↦ U.smul_mem a hx⟩,(subspaceIdeal_dimension U pos).1.2.1,
    inside,(subspace_affineDim U).trans ((congrArg (fun m : ℕ ↦ (m : WithBot ℕ∞)) rank).trans dim.symm)⟩

/-- The free-coefficient space of the specified presentation, including
all original vertex directions, is an actual maximal singular component.
The number of all such components is uniformly bounded in the equation. -/
theorem NormalForms.singleLine_freeSpace_components {F : Poly k n} (M : NormalForms k 4 f)
    (hom : F.IsHomogeneous 3) (hf : 1≤f) (L : Vec k n →ₗ[k] Vec k f × Vec k 4)
    (sur : Function.Surjective L)
    (values : ∀ x,eval x F=dot (L x).1 (M.mapValue (L x).2)+eval (L x).2 M.residual)
    (line : singleLine M.base) (gen : M.genericallyFinite) (small : ∀ y≠0,affineDim (M.fiber y)≤1) :
    let S := ((LinearMap.snd k (Vec k f) (Vec k 4)).comp L).ker
    finrank k S=n-4 ∧ maxSingularComponent F (S:Set _) ∧
      {C | maxSingularComponent F C}.Finite ∧ {C | maxSingularComponent F C}.ncard≤3*2^n := by
  intro S
  let N := (LinearMap.snd k (Vec k f) (Vec k 4)).comp L
  have onto : Function.Surjective N := fun t ↦ by
    obtain ⟨x,hx⟩ := sur (0,t)
    exact ⟨x,congrArg Prod.snd hx⟩
  have dimS := N.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at dimS
  have rank : finrank k S=n-4 := by change finrank k N.ker=n-4;omega
  have size : f+4≤n := by simpa [finrank_prod] using LinearMap.finrank_le_finrank_of_surjective sur
  have model : M.hasModel F := ⟨L,sur,values⟩
  exact ⟨rank,M.singleLine_singularPlane_component model line gen small hf S rank
    (fun x hx ↦ M.singular_of_normalZero L values x hx),cubic_maxSingularComponents_card hom (by omega)
      (M.singleLine_singularDimension model line gen small) (by omega)⟩

/-- The geometric single-line hypotheses of `Claim.singleLineSmallFibers` imply singular
codimension three in the original hypersurface over the given field. -/
theorem singleLineSmallFibres_singularCodim {K : Type} [Field K] [CharZero K] {F : Poly K n}
    (shape : geomNormal F 4 f (fun M ↦ singleLine M.base ∧ M.genericallyFinite ∧
      ∀ y≠0,affineDim (M.fiber y)≤1)) : singularCodim F 3 := by
  obtain ⟨M,model,line,gen,small⟩ := shape
  obtain ⟨L,sur,values⟩ := model
  have size : f+4≤n := by simpa [finrank_prod] using LinearMap.finrank_le_finrank_of_surjective sur
  exact ⟨n-4,M.singleLine_singularDimension ⟨L,sur,values⟩ line gen small,by omega⟩

end DimensionGrowth
