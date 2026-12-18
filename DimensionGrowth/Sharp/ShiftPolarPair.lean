/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MidpointExceptionalDirections
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.ConeComponents
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.DivisorialCubicSections
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.VertexDisplacements
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarDisplacementStrata
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.Algebra.BigOperators.Associated

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.MaximalCubicGaussFibres
public import DimensionGrowth.Sharp.ShiftGradient
public import DimensionGrowth.Sharp.ShiftHyperplane
import Mathlib.Tactic

/-! Exact endpoint. Adapted from MaximalCubicGaussFibres. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.SharpShift


variable {k : Type} [Field k] [IsAlgClosed k] {n b : ℕ} {F : Poly k n}

theorem independentPolars (hom : F.IsHomogeneous 3) (small : n-effective F < b)
    (P : Ideal (Poly k n)) (R : Ideal (Poly k n)) (dim : affineDim (zeroLocus k R)=↑(b+1))
    (hit : ∀ u ∈ zeroLocus k R, polar F u ∈ P) :
    ∃ Q W : Poly k n, Q.IsHomogeneous 2 ∧ W.IsHomogeneous 2 ∧
      Q ∈ P ∧ W ∈ P ∧ Q ≠ 0 ∧ ¬ Q ∣ W := by
  classical
  let U := Submodule.span k (zeroLocus k R)
  let D := Fintype.linearCombination k (fun i ↦ pderiv i F)
  let E := D.comp U.subtype
  have upper : finrank k E.ker ≤ finrank k D.ker := by
    rw [← Submodule.finrank_map_subtype_eq U]
    apply Submodule.finrank_mono
    rintro _ ⟨x,h,rfl⟩
    exact h
  have min := affineDim_mono (show zeroLocus k R ⊆ (U:Set _) from Submodule.subset_span)
  rw [dim,subspace_affineDim] at min
  have le : b+1 ≤ finrank k U := by exact_mod_cast min
  have cap : effective F+finrank k D.ker=n := (vertex_kernel_rank F).2
  have big : 2 ≤ finrank k E.range := by
    have dimE := E.finrank_range_add_finrank_ker
    omega
  have vanish : U ≤ Submodule.comap D (P.restrictScalars k) :=
    Submodule.span_le.mpr (fun x hx ↦ hit x hx)
  obtain ⟨Q,hQ,nQ⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Submodule.one_le_finrank_iff.mp (show 1 ≤ finrank k E.range by omega))
  have properties (Y : Poly k n) (hy : Y ∈ E.range) : Y.IsHomogeneous 2 ∧ Y ∈ P := by
    obtain ⟨y,rfl⟩ := hy
    exact ⟨cubicPolar_homogeneous hom y.val,vanish y.property⟩
  obtain ⟨hq,mq⟩ := properties _ hQ
  have ex : ∃ W ∈ E.range, ¬ Q ∣ W := by
    by_contra! all
    have sub : E.range ≤ Submodule.span k ({Q} : Set (Poly k n)) := by
      intro W hW
      by_cases zero : W = 0
      · rw [zero]; exact Submodule.zero_mem _
      obtain ⟨g,eq⟩ := all W hW
      have dg := totalDegree_mul_of_isDomain nQ (right_ne_zero_of_mul (eq ▸ zero : Q*g≠0))
      rw [← eq,(properties _ hW).1.totalDegree zero,hq.totalDegree nQ] at dg
      have con := totalDegree_eq_zero_iff_eq_C.mp (show g.totalDegree=0 by omega)
      exact Submodule.mem_span_singleton.mpr ⟨g.coeff 0,by rw [smul_eq_C_mul,←con,mul_comm,←eq]⟩
    have bound := Submodule.finrank_mono sub
    rw [finrank_span_singleton nQ] at bound
    omega
  obtain ⟨W,hW,nd⟩ := ex
  exact ⟨Q,W,hq,(properties _ hW).1,mq,(properties _ hW).2,nQ,nd⟩

omit [IsAlgClosed k] in
theorem noLinear (P : Ideal (Poly k n))
    (span : Submodule.span k (zeroLocus k P)=⊤) (L : Poly k n)
    (mem : L ∈ P) (hom : L.IsHomogeneous 1) : L = 0 := by
  obtain ⟨a,rfl⟩ := homogeneous_one hom
  have le : Submodule.span k (zeroLocus k P) ≤ LinearMap.ker (dotProductEquiv k _ a) := by
    apply Submodule.span_le.mpr
    intro x hx
    change a ⬝ᵥ x = 0
    have h : eval x (linForm a) = 0 := hx _ mem
    simpa [linForm,dotProduct] using h
  rw [span] at le
  have z : dotProductEquiv k _ a=0 := LinearMap.ker_eq_top.mp (top_unique le)
  have az : a=0 := (dotProductEquiv k (Fin n)).injective (z.trans (map_zero _).symm)
  simp [az,linForm]

end DimensionGrowth.SharpShift
