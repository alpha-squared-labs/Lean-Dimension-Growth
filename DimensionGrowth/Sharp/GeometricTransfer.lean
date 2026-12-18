/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Sharp.WitnessPull
public import DimensionGrowth.Sharp.QuarticTests
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.VertexDisplacements
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.GoodSurfaceFrames
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines
public import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannIncidence
public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import Mathlib.Tactic

@[expose] public noncomputable section
open Module Matrix MvPolynomial Filter
open scoped Classical
namespace DimensionGrowth.SharpTest

variable {K : Type} [Field K] [NumberField K] {n g : ℕ} {F : Poly K n}
  {U : Submodule K (Vec K n)} {z : Fin 4 → Vec K n}

def frameBudget (n : ℕ) := 4*n + blockBound lineCap + blockBound (blockBound pairCap) + 4*lineCap + 1

theorem geometricFull (full : ∀ v ∈ vertex F, v = 0) :
    ∀ v, polar (geometric F) v = 0 → v = 0 := by
  let D := Fintype.linearCombination K (fun i ↦ pderiv i F)
  have eq : D.ker = ⊥ := by
    apply eq_bot_iff.mpr
    intro v hv
    exact full v (by rw [(vertex_kernel_rank F).1];exact hv)
  have rk : effective F + finrank K D.ker = n := (vertex_kernel_rank F).2
  rw [eq,finrank_bot,add_zero] at rk
  let E := Fintype.linearCombination (Alg K) (fun i ↦ pderiv i (geometric F))
  have er : effective (geometric F) + finrank (Alg K) E.ker = n := (vertex_kernel_rank (geometric F)).2
  rw [geometric,effective_baseChange,rk] at er
  have zero := Submodule.finrank_eq_zero.mp (show finrank (Alg K) E.ker = 0 by omega)
  intro v hv
  change v ∈ E.ker at hv
  rwa [zero,Submodule.mem_bot] at hv

theorem frameSpace (z : Fin 4 → Vec K n) :
    spaceOf (geometricFrame z) = baseSpace (Submodule.span K (Set.range z)) := by
  rw [spaceOf,baseSpace_span_frame]
  have e : rows (geometricFrame z) = ((Matrix.of z).map (algebraMap K (Alg K))).row := by
    funext i j
    simp [rows,geometricFrame]
  rw [e]

theorem frameRange (b : Basis (Fin 4) K U) : (frameEmbedding b).range = U := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact (b.equivFun.symm x).property
  · intro x hx
    exact ⟨b.equivFun ⟨x,hx⟩,by simp [frameEmbedding]⟩

def liftedFrame (b : Basis (Fin 4) K U) :=
  ((frameEmbedding b).toMatrix'.map (algebraMap K (Alg K))).mulVecLin

theorem liftPull (F : Poly K n) (b : Basis (Fin 4) K U) :
    geometric (linearPullback (frameEmbedding b) F) = linearPullback (liftedFrame b) (geometric F) :=
  linearPullback_baseChange _ _ _

theorem frameProperties (good : ¬SharpPencil.bad F 4 U) (b : Basis (Fin 4) K U) :
    (linearPullback (liftedFrame b) (geometric F)).IsHomogeneous 4 ∧
      Irreducible (linearPullback (liftedFrame b) (geometric F)) := by
  have geo : geoForm 4 (linearPullback (frameEmbedding b) F) :=
    Classical.byContradiction (fun h ↦ good ⟨4,_,frameRange b,h⟩)
  rw [←liftPull]
  exact ⟨geo.1.map _,geo.2⟩

theorem exceptionSet {k : Type} [Field k] [Infinite k] {n g : ℕ} {P : Poly k n} (size : 1 ≤ n)
    (cap : n ≤ g) (bound : P.totalDegree ≤ g) (nz : P ≠ 0) :
    complexity {x | eval x P = 0} g ∧ dimAtMost {x | eval x P = 0} ((n-1 : ℕ) : ℤ) := by
  constructor
  · refine ⟨cap,[⟨[P],[]⟩],by simp;omega,?_,by simp [Chart.carrier]⟩
    simp only [List.mem_singleton]
    rintro _ rfl
    simpa [Chart.bounded] using And.intro (size.trans cap) bound
  cases n with
  | zero => omega
  | succ n => exact hypersurface_dimAtMost nz

end DimensionGrowth.SharpTest

