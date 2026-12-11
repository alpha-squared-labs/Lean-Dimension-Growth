/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldNormalBaseDivisors
public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.PolynomialMapImageDimension
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricsThroughSpanningCone
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagHeightTests
import Mathlib.Algebra.MvPolynomial.Funext

/-! At least four linearly independent homogeneous quadrics have
Jacobian rank at least three at the generic point. Apply the quadratic
polar-rank bound on the whole affine source to their linear span.
For the linear singular fourfold in the cubic sevenfold classification this lower bound
matches the upper bound coming from the ambient cubic's Hessian. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k] {n f : ℕ}

/-- A single nonzero minor detects rank at least three for the given
quadrics on a principal open of the source, in any number of variables. -/
theorem fourQuadrics_genericJacobian (Q : Fin f → Poly k n) (quadratic : ∀ i,(Q i).IsHomogeneous 2)
    (ind : LinearIndependent k Q) (large : 4≤f) :
    ∃ P : Poly k n,P≠0 ∧ ∀ y,eval y P≠0 → 3≤(jacobian Q y).rank := by
  classical
  let L := FractionRing (Poly k n)
  let φ := IsScalarTower.toAlgHom k (Poly k n) L
  let x (i : Fin n) := φ (X i)
  have ev : aeval x=φ := by ext i; simp [x]
  have generic (F : Poly k n) : aeval x F=0 ↔ ∀ y∈(Set.univ : Set (Vec k n)),eval y F=0 := by
    rw [ev]
    change algebraMap (Poly k n) L F=0 ↔ _
    rw [map_eq_zero_iff _ (IsFractionRing.injective (Poly k n) L)]
    exact ⟨fun e _ _ ↦ e ▸ map_zero _,fun h ↦ MvPolynomial.funext (fun y ↦ (h y (Set.mem_univ y)).trans (map_zero _).symm)⟩
  let W := Submodule.span k (Set.range Q)
  let : Module.Finite k W := Module.Finite.span_of_finite k (Set.finite_range Q)
  have hom : W≤homogeneousSubmodule (Fin n) k 2 := Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact quadratic i)
  have polar := spanningQuadrics_polarRank (by exact Submodule.span_univ) x generic W (fun _ g ↦ hom g)
  let T : Matrix (Fin f) (Fin n) (Poly k n) := fun i j ↦ pderiv j (Q i)
  let A := T.map φ.toRingHom
  let U := Submodule.span L (Set.range A.row)
  have reduced : conormalSpan x W≤U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,hg,rfl⟩
    have sub : W≤(U.restrictScalars k).comap (polarEvaluation (k:=k) x) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change genericGradient x (Q i)∈U
      have same : genericGradient x (Q i)=A.row i := by funext j; exact DFunLike.congr_fun ev _
      exact same ▸ Submodule.subset_span (Set.mem_range_self i)
    exact sub hg
  have rankUpper := Submodule.finrank_mono reduced
  change finrank L (conormalSpan x W) ≤ finrank L (Submodule.span L (Set.range A.row)) at rankUpper
  rw [A.finrank_span_range_row] at rankUpper
  have wdim : finrank k W=f := (finrank_span_eq_card ind).trans (Fintype.card_fin _)
  have rank : 3≤A.rank := by
    by_contra! low
    have cap : finrank L (conormalSpan x W)≤2 := by omega
    have bound := Nat.mul_le_mul cap (Nat.add_le_add_right cap 1)
    change 2*finrank k W≤finrank L (conormalSpan x W)*(finrank L (conormalSpan x W)+1) at polar
    omega
  obtain ⟨a,b,nz⟩ := (flagFrame_rank_iff_minor A 3).mp rank
  let P := (T.submatrix a b).det
  have origin : P≠0 := fun zero ↦ nz (by rw [show A=T.map φ.toRingHom from rfl,
    ←φ.toRingHom.map_det_submatrix,show (T.submatrix a b).det=0 from zero,map_zero])
  refine ⟨P,origin,fun y hy ↦ (flagFrame_rank_iff_minor _ _).mpr ⟨a,b,?_⟩⟩
  exact (eval y).map_det_submatrix T a b ▸ hy

/-- On a nonempty principal open the actual quaternary Jacobian in
the cubic sevenfold classification has rank exactly three. Every normal coordinate is used,
and the quadrics have no common factor. -/
theorem sevenfold_linearSpan_genericRank {K : Type} [Field K] [CharZero K] {F : Poly K 9}
    (geo : geoForm 3 F) (large : 8≤effective F) (image : affineDim (gaussCone (geometric F))≤5)
    (sing : affineDim (singularCone (geometric F))=5) (span : spanCase F 4) :
    ∃ s, ∃ M : NormalForms (Alg K) 4 s, M.hasModel (geometric F) ∧ (s=4 ∨ s=5) ∧
      (∀ y,(jacobian M.outputs y).rank≤3) ∧ ¬M.genericallyFinite ∧
      (∀ p,(∀ i,p∈vertex (M.outputs i)) → p=0) ∧ (∀ D,(∀ i,D∣M.outputs i) → IsUnit D) ∧
      ∃ P : Poly (Alg K) 4,P≠0 ∧ ∀ y,eval y P≠0 → (jacobian M.outputs y).rank=3 := by
  obtain ⟨s,M,model,outputs,upper,fib,essential,divisors⟩ := sevenfold_linearSpan_normalBase geo large image sing span
  obtain ⟨P,np,lower⟩ := fourQuadrics_genericJacobian M.outputs M.quadratic M.independent (by omega)
  exact ⟨s,M,model,outputs,upper,fib,essential,divisors,P,np,fun y hy ↦ (upper y).antisymm (lower y hy)⟩

/-- The affine closure of the quaternary output image has dimension
three, so that the projectivized normal image is a surface. -/
theorem sevenfold_linearSpan_imageSurface {K : Type} [Field K] [CharZero K] {F : Poly K 9}
    (geo : geoForm 3 F) (large : 8≤effective F) (image : affineDim (gaussCone (geometric F))≤5)
    (sing : affineDim (singularCone (geometric F))=5) (span : spanCase F 4) :
    ∃ s, ∃ M : NormalForms (Alg K) 4 s, M.hasModel (geometric F) ∧ (s=4 ∨ s=5) ∧
      affineDim (Set.range M.mapValue)=3 ∧ (∀ p,(∀ i,p∈vertex (M.outputs i)) → p=0) ∧
      ∀ D,(∀ i,D∣M.outputs i) → IsUnit D := by
  obtain ⟨s,M,model,outputs,upper,_,essential,divisors,P,np,rank⟩ :=
    sevenfold_linearSpan_genericRank geo large image sing span
  obtain ⟨x,nz⟩ : ∃ x : Vec (Alg K) 4,eval x P≠0 := by
    by_contra! all
    exact np (MvPolynomial.funext fun x ↦ (all x).trans (map_zero _).symm)
  exact ⟨s,M,model,outputs,polynomialImage_dimension_of_jacobian M.outputs upper ⟨x,(rank x nz).ge⟩,
    essential,divisors⟩

end DimensionGrowth
