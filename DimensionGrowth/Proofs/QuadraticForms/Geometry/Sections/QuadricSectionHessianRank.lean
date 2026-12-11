/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricShiftRanks
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fourfolds.FourfoldSpaceIncidence
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.VertexDisplacements
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.GaussMaps.CubicHessianMap
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Nullstellensatz

/-! The quadric-component branch of the extremal hyperplane section.
The Hessian rank bound is assumed only at points of the section. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] {m : ℕ}

/-- Removing a proper linear subspace from a nonlinear irreducible
homogeneous hypersurface leaves points spanning the ambient space. -/
theorem irreducibleHypersurface_span_outside {d : ℕ} {G : Poly k m}
    (hom : G.IsHomogeneous d) (irr : Irreducible G) (degree : 2 ≤ d)
    (H : Submodule k (Vec k m)) (proper : H ≠ ⊤) :
    Submodule.span k {x : Vec k m | eval x G = 0 ∧ x ∉ H} = ⊤ := by
  let U := {x : Vec k m | eval x G = 0 ∧ x ∉ H}
  by_contra deficient
  obtain ⟨P,linP,nzP,vanP⟩ := linearForm_on_proper_subspace (Submodule.span k U) deficient
  obtain ⟨Q,linQ,nzQ,vanQ⟩ := linearForm_on_proper_subspace H proper
  let I := Ideal.span {G}
  have prime : I.IsPrime := (Ideal.span_singleton_prime irr.ne_zero).mpr irr.prime
  have noLinear (L : Poly k m) (lin : L.IsHomogeneous 1) (nz : L ≠ 0) : L ∉ I := by
    intro mem
    have le := totalDegree_le_of_dvd_of_isDomain (Ideal.mem_span_singleton.mp mem) nz
    rw [hom.totalDegree irr.ne_zero,lin.totalDegree nz] at le
    omega
  have both : Q * P ∈ vanishingIdeal k (zeroLocus k I) := by
    intro x hx
    change eval x (Q * P) = 0
    rw [map_mul]
    by_cases inside : x ∈ H
    · exact mul_eq_zero_of_left (vanQ x inside) _
    · have onG : eval x G = 0 := hx G (Ideal.subset_span (Set.mem_singleton _))
      exact mul_eq_zero_of_right _ (vanP x (Submodule.subset_span (show x ∈ U from ⟨onG,inside⟩)))
  rw [vanishingIdeal_zeroLocus_eq_radical,prime.radical] at both
  exact (prime.mem_or_mem both).elim (noLinear Q linQ nzQ) (noLinear P linP nzP)

/-- If the Hessian has rank at most four on the section, the radical
of a normal flag of transverse rank at least three lies in the vertex
of the cubic. Its transverse rank is three or four. -/
theorem normalFlag_sectionHessian_radical [NeZero (2 : k)] {G : Poly k m}
    (hom : G.IsHomogeneous 3) (irr : Irreducible G) {A S H : Submodule k (Vec k m)}
    {R : ℕ} (flag : normalFlag G A S H R) (large : 3 ≤ R)
    (rankOn : ∀ x : Vec k m, eval x G = 0 → (hessian G x).rank ≤ 4) :
    A ≤ (cubicHessianMap G).ker ∧ R ≤ 4 := by
  let U := {x : Vec k m | eval x G = 0 ∧ x ∉ H}
  have dimH := flag.2.2.1
  have proper : H ≠ ⊤ := by
    intro eq
    rw [eq,finrank_top,finrank_fin_fun] at dimH
    omega
  have spans : Submodule.span k U = ⊤ := irreducibleHypersurface_span_outside hom irr (by decide) H proper
  obtain ⟨x₀,h₀⟩ : U.Nonempty := by
    by_contra empty
    have incl : Submodule.span k U ≤ H := Submodule.span_le.mpr fun x hx ↦ (empty ⟨x,hx⟩).elim
    exact proper (top_unique (spans ▸ incl))
  have bounds (x : Vec k m) (hx : x ∈ U) :
      R + 2 * finrank k (A.map (hessian G x).mulVecLin) ≤ 4 :=
    (normalFlag_offHessian_rank hom flag x hx.2).trans (rankOn x hx.1)
  let D := cubicHessianMap G
  refine ⟨?_,by have := bounds x₀ h₀; omega⟩
  show A ≤ D.ker
  intro a ha
  let M := (hessian G a).mulVecLin
  have cover : Submodule.span k U ≤ M.ker := by
    apply Submodule.span_le.mpr
    intro x hx
    have cap := bounds x hx
    have zero := Submodule.finrank_eq_zero.mp
      (show finrank k (A.map (hessian G x).mulVecLin) = 0 by omega)
    have member : (hessian G x).mulVecLin a ∈ A.map (hessian G x).mulVecLin :=
      Submodule.mem_map_of_mem ha
    change hessian G a *ᵥ x = 0
    rw [cubicHessian_mul_swap hom a x]
    exact (Submodule.mem_bot k).mp (zero ▸ member)
  have all : M.ker = ⊤ := top_unique (spans ▸ cover)
  change D a = 0
  rw [show D a = _ from cubicHessianMap_apply hom a]
  ext i j
  have van : hessian G a *ᵥ Pi.single j 1 = 0 := (show Pi.single j 1 ∈ M.ker by rw [all]; trivial)
  simpa using congrFun van i

/-- The codimension-two quadric branch of a rank-four section has
at most six effective variables. -/
theorem normalFlag_sectionHessian_effective_le_six [NeZero (2 : k)] {G : Poly k m}
    (hom : G.IsHomogeneous 3) (irr : Irreducible G) {A S H : Submodule k (Vec k m)}
    {R : ℕ} (flag : normalFlag G A S H R) (codim : finrank k S + 2 = m) (large : 3 ≤ R)
    (rankOn : ∀ x : Vec k m, eval x G = 0 → (hessian G x).rank ≤ 4) :
    effective G ≤ 6 := by
  obtain ⟨radical,small⟩ := normalFlag_sectionHessian_radical hom irr flag large rankOn
  have vert : effective G + finrank k (cubicHessianMap G).ker = m := by
    rw [cubicHessianMap_ker hom]
    exact (vertex_kernel_rank G).2
  obtain ⟨_,_,_,_,_,_,_,rank⟩ := flag.2.2.2
  have := Submodule.finrank_mono radical
  omega

end DimensionGrowth
