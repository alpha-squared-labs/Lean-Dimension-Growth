/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointSegreFibres
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularComponentCover
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricGeometry
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.SubspaceDegree
import all DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldHessianIncidence

/-! The base in `Claim.lineAndIsolatedPoints` is the union of its distinguished plane and the
rays through the finitely many projective points outside the line. -/
public noncomputable section
open Module Submodule MvPolynomial
namespace DimensionGrowth.LinePoint
variable {k : Type} [Field k] {f : ℕ}

/-- Off the marked vector plane, each zero lies on the ray through its
actual projective base point. -/
theorem outsideRay (M : NormalForms k 4 f) (U : Submodule k (Vec k 4)) {x : Vec k 4}
    (out : x∉U) (hx : M.mapValue x=0) :
    ∃ q ∈ M.base \ linearPoints U, x∈q.submodule := by
  have nx : x≠0 := fun h ↦ out (h ▸ U.zero_mem)
  let q := Projectivization.mk k x nx
  obtain ⟨a,ha⟩ := Projectivization.exists_smul_eq_mk_rep k x nx
  have rep : (a:k) • x=q.rep := ha
  refine ⟨q,⟨?_,?_⟩,?_⟩
  · change M.mapValue q.rep=0
    rw [←rep,M.quadraticValue_scale,hx,smul_zero]
  · change q.rep∉U
    rw [←rep];exact fun h ↦ out ((Submodule.smul_mem_iff U a.ne_zero).mp h)
  rw [show q=Projectivization.mk k x nx from rfl,Projectivization.submodule_mk]
  exact mem_span_singleton_self _

/-- In a linear space of zeros, a direction outside the line forces
the entire space into a single ray. -/
theorem zeroSubspace [Infinite k] (M : NormalForms k 4 f) (U Z : Submodule k (Vec k 4))
    (fin : (M.base \ linearPoints U).Finite) (van : ∀ x∈Z,M.mapValue x=0) :
    Z≤U ∨ finrank k Z≤1 := by
  classical
  by_cases low : finrank k Z≤1
  · exact Or.inr low
  let T := M.base \ linearPoints U
  let _ : Fintype T := fin.fintype
  let planes : Option T → Submodule k (Vec k 4) := Option.elim' U (fun q : T ↦ q.val.submodule)
  let I (i) := vanishingIdeal k ((planes i) : Set (Vec k 4))
  have cover (x) (hx : x∈Z) (_ : x≠0) : ∃ i,x∈zeroLocus k (I i) := by
    by_cases xu : x∈U
    · exact ⟨none,(subspace_zeroLocus U).symm ▸ xu⟩
    obtain ⟨q,hq,mem⟩ := outsideRay M U xu (van x hx)
    exact ⟨some ⟨q,hq⟩,(subspace_zeroLocus q.submodule).symm ▸ mem⟩
  obtain ⟨i,hi⟩ := subspace_in_finite_cover Z (d:=finrank k Z-1) (by omega) I cover
  have inside : Z≤planes i := by
    intro x hx
    exact (subspace_zeroLocus _).le (fun P hP ↦ hi hP x hx)
  cases i with
  | none => exact Or.inl inside
  | some q => exact Or.inr ((Submodule.finrank_mono inside).trans_eq q.val.finrank_submodule)

/-- The base points retained by the original endpoint open have affine
dimension at most one, also when the open removes additional conjugates. -/
theorem retainedZeroDimension [Infinite k] (M : NormalForms k 4 f) (U : Submodule k (Vec k 4))
    (fin : (M.base \ linearPoints U).Finite) :
    dimAtMost {x | x∉U ∧ M.mapValue x=0} 1 := by
  let T := M.base \ linearPoints U
  let _ : Fintype T := fin.fintype
  let ray (q : T) : Set (Vec k 4) := q.val.submodule
  have dim (q : T) : dimAtMost (ray q) (1:ℕ) := dimAtMost_of_affineDim_le _ (d:=1)
    (by rw [show ray q=(q.val.submodule : Set (Vec k 4)) from rfl,subspace_affineDim,q.val.finrank_submodule])
  apply dimAtMost_subset _ (finiteUnion_dim ray dim)
  rintro x ⟨out,on⟩
  obtain ⟨q,hq,xq⟩ := outsideRay M U out on
  exact Set.mem_iUnion.mpr ⟨⟨q,hq⟩,xq⟩

end DimensionGrowth.LinePoint
