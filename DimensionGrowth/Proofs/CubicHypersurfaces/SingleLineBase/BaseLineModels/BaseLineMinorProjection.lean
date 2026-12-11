/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.Estimates.SixOutputKernelMinors
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectionNormalization
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricPlane

/-! Projecting the cone of two-by-four matrices with vanishing minors
from a disjoint centre preserves finiteness of every affine fibre. On
the seven quadrics through a line, a nonzero matrix has at most two
preimages, so this also gives finite nonzero levels for any number of outputs. -/

public noncomputable section
open MvPolynomial
open scoped Classical
namespace DimensionGrowth.BaseLineSix

variable {k : Type} [Field k] [IsAlgClosed k] {f : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra

/-- A centre disjoint from the projectivized determinantal cone gives
a finite fibre on the cone at every output, including zero. -/
theorem minorCone_fibre_finite (A : Vec k 7 →ₗ[k] Vec k f)
    (disjoint : ∀ D, A D=0 → (∀ i j, minor D i j=0) → D=0) (y : Vec k f) :
    {D : Vec k 7 | (∀ i j, minor D i j=0) ∧ A D=y}.Finite := by
  let a : Fin 4 → Fin 7 := ![0,1,3,4]
  let b : Fin 4 → Fin 7 := ![1,2,5,6]
  let Q (p : Fin 4 × Fin 4) : Poly k 7 :=
    X (a p.1)*X (b p.2)-X (a p.2)*X (b p.1)
  have value (D : Vec k 7) (i j : Fin 4) : aeval D (Q (i,j))=minor D i j := by
    have h₁ (l : Fin 4) : up D l=D (a l) := by fin_cases l <;> rfl
    have h₂ (l : Fin 4) : down D l=D (b l) := by fin_cases l <;> rfl
    simp [Q,minor,h₁,h₂]
  let I := Ideal.span (Set.range Q)
  have graded : I.IsHomogeneous (homogeneousSubmodule (Fin 7) k) := by
    apply Ideal.homogeneous_span
    rintro _ ⟨p,rfl⟩
    exact ⟨2,((isHomogeneous_X ..).mul (isHomogeneous_X ..)).sub
      ((isHomogeneous_X ..).mul (isHomogeneous_X ..))⟩
  have locus (D : Vec k 7) : D∈zeroLocus k I ↔ ∀ i j,minor D i j=0 := by
    rw [show I=Ideal.span _ from rfl,zeroLocus_span]
    change (∀ P∈Set.range Q,aeval D P=0) ↔ _
    simp only [Set.forall_mem_range,Prod.forall,value]
  let L (i : Fin f) := functionalPolynomial ((LinearMap.proj i).comp A)
  have evalL (D : Vec k 7) (i : Fin f) : aeval D (L i)=A D i := eval_functionalPolynomial ..
  have finite := finite_of_projectionCentre (E:=k) I
    (fun _ h t ↦ homogeneousComponent_mem_of_mem graded h t) L (fun _ ↦ functionalPolynomial_hom _)
    (fun D hD van ↦ disjoint D (funext fun i ↦ (evalL D i).symm.trans (van i)) ((locus D).mp hD))
  apply (projectionAlgebra_finite_fibre I L finite y).subset
  rintro D ⟨minors,level⟩
  exact ⟨(locus D).mpr minors,fun i ↦ (evalL D i).trans (congrFun level i)⟩

/-- A nonzero level of the projected seven quadratic monomials is
finite whenever the projection centre misses the minor cone. -/
theorem nonzeroLevel_finite_of_disjoint (A : Vec k 7 →ₗ[k] Vec k f)
    (disjoint : ∀ D, A D=0 → (∀ i j, minor D i j=0) → D=0) (y : Vec k f) (ny : y≠0) :
    {x : Vec k 4 | A (baseLineQuadraticValue x)=y}.Finite := by
  let T := {D : Vec k 7 | (∀ i j,minor D i j=0) ∧ A D=y}
  have levels (D : Vec k 7) (hD : D∈T) : {x : Vec k 4 | baseLineQuadraticValue x=D}.Finite := by
    rcases ({x : Vec k 4 | baseLineQuadraticValue x=D} : Set _).eq_empty_or_nonempty with empty | ⟨p,hp⟩
    · rw [empty]
      exact Set.finite_empty
    have hp' : baseLineQuadraticValue p=D := hp
    have off : p 0≠0 ∨ p 1≠0 := by
      by_contra! zero
      have z := (baseLineQuadraticValue_zero p).mpr zero
      exact ny (hD.2.symm.trans (hp' ▸ z ▸ A.map_zero))
    apply (Set.toFinite ({p,-p} : Set (Vec k 4))).subset
    intro x hx
    exact (baseLineQuadraticValue_eq_iff p x off).mp ((show baseLineQuadraticValue x=D from hx).trans hp'.symm)
  apply ((minorCone_fibre_finite A disjoint y).biUnion levels).subset
  intro x hx
  exact Set.mem_iUnion₂.mpr ⟨baseLineQuadraticValue x,⟨minor_value x,hx⟩,rfl⟩

end DimensionGrowth.BaseLineSix
