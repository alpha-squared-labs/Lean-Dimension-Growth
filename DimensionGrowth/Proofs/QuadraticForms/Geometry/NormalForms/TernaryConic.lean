/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricHyperplanes
public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! An irreducible plane conic over an algebraically closed field of
characteristic zero spans its plane and has no singular projective point. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k]

/-- A nonlinear irreducible homogeneous hypersurface spans the ambient
vector space. In particular a projection onto a plane conic has rank three. -/
theorem irreducibleHypersurface_span {n d : ℕ} {F : Poly k n} (hom : F.IsHomogeneous d)
    (irr : Irreducible F) (nd : 2 ≤ d) :
    Submodule.span k {x : Vec k n | eval x F = 0} = ⊤ := by
  let S := {x : Vec k n | eval x F = 0}
  by_contra neq
  obtain ⟨f,nf,ker⟩ := (Submodule.span k S).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr neq)
  let L := functionalPolynomial f
  have nz : L ≠ 0 := by
    intro zero
    apply nf
    apply LinearMap.ext
    intro x
    exact (eval_functionalPolynomial f x).symm.trans (show eval x L = 0 by rw [zero,map_zero])
  let I := Ideal.span {F}
  have : I.IsPrime := (Ideal.span_singleton_prime irr.ne_zero).mpr irr.prime
  have points : zeroLocus k I = S := by
    ext x
    simp [I,S,zeroLocus_span,aeval_eq_eval]
  have van : L ∈ vanishingIdeal k (zeroLocus k I) := by
    rw [points]
    intro x hx
    change eval x L = 0
    exact (eval_functionalPolynomial f x).trans (ker (Submodule.subset_span hx))
  rw [IsPrime.vanishingIdeal_zeroLocus] at van
  have le := totalDegree_le_of_dvd_of_isDomain (Ideal.mem_span_singleton.mp van) nz
  rw [hom.totalDegree irr.ne_zero, (functionalPolynomial_hom f).totalDegree nz] at le
  omega

/-- A nonzero singular vector on an irreducible ternary quadric would
span a whole projective line on it with a second isotropic direction.
The equation of this line would divide the irreducible quadratic. -/
theorem irreducibleTernaryQuadric_smooth [CharZero k] {Q : Poly k 3}
    (hom : Q.IsHomogeneous 2) (irr : Irreducible Q) (z : Vec k 3)
    (sing : ∀ i, gradientAt Q z i = 0) : z = 0 := by
  classical
  by_contra nz
  let S := {x : Vec k 3 | eval x Q = 0}
  let U := Submodule.span k {z}
  have proper : U ≠ ⊤ := by
    intro top
    have dim : finrank k U ≤ 1 := by
      simpa [U] using finrank_span_le_ncard (R := k) ({z} : Set (Vec k 3)) (Set.finite_singleton _)
    rw [top,finrank_top,finrank_fin_fun] at dim
    omega
  obtain ⟨w,hw,outside⟩ : ∃ w ∈ S, w ∉ U := by
    by_contra! none
    apply proper
    have sub : Submodule.span k S ≤ U := Submodule.span_le.mpr none
    rw [show Submodule.span k S = ⊤ from irreducibleHypersurface_span hom irr (by decide)] at sub
    exact top_unique sub
  have ind : LinearIndependent k ![w,z] := linearIndependent_fin2.mpr ⟨nz,fun a eq ↦
    outside (Submodule.mem_span_singleton.mpr ⟨a,eq⟩)⟩
  let W := Submodule.span k ({w,z} : Set _)
  have rank : finrank k W = 2 := by
    have pair : Set.range ![w,z] = ({w,z} : Set _) := by
      ext x
      simp [or_comm]
    change finrank k (Submodule.span k ({w,z} : Set _)) = 2
    rw [← pair]
    exact (finrank_span_eq_card ind).trans (Fintype.card_fin 2)
  obtain ⟨A, sym, grad, diagonal⟩ := quadric_gradient hom
  let B := A.toBilin'
  have symm : B.IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr sym
  have Az : A *ᵥ z = 0 := by
    ext i
    simpa [gradientAt,grad,linForm,Matrix.mulVec,dotProduct] using sing i
  have rad (x) : B x z = 0 := by rw [show B = A.toBilin' from rfl,Matrix.toBilin'_apply',Az,dotProduct_zero]
  have bw : B w w = 0 := (Matrix.toBilin'_apply' ..).trans ((diagonal w).trans (by rw [show eval w Q = 0 from hw,mul_zero]))
  have van (x) (hx : x ∈ W) : eval x Q = 0 := by
    obtain ⟨a,b,rfl⟩ := Submodule.mem_span_pair.mp hx
    have diag : B (a • w + b • z) (a • w + b • z) = 2*eval (a • w + b • z) Q :=
      (Matrix.toBilin'_apply' ..).trans (diagonal _)
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
      symm.eq z w,rad,bw,mul_zero,add_zero] at diag
    exact (mul_eq_zero.mp diag.symm).resolve_left (by norm_num)
  obtain ⟨L,one,pr,dvd,_⟩ := hyperplaneFactor W rank Q van
  have back := (pr.irreducible.associated_of_dvd irr dvd).symm.dvd
  have le := totalDegree_le_of_dvd_of_isDomain back pr.ne_zero
  rw [hom.totalDegree irr.ne_zero,one] at le
  omega

end DimensionGrowth
