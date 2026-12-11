/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectionDegree
import Mathlib.Algebra.MvPolynomial.Funext

/-! Transport a projective curve and its affine points through one invertible
linear coordinate change. In each degree the two coordinate rings have the
same Hilbert function. The change may have arbitrary number-field entries. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [Infinite k] {n : ℕ}

/-- The coordinates of `e x` belong to the original projective space. -/
def linearChangeIdeal (e : Vec k n ≃ₗ[k] Vec k n) (I : Ideal (Poly k n)) : Ideal (Poly k n) :=
  I.comap (linearPullback e.symm.toLinearMap).toRingHom

private theorem pullback_cancel (e : Vec k n ≃ₗ[k] Vec k n) (g : Poly k n) :
    linearPullback e.symm.toLinearMap (linearPullback e.toLinearMap g) = g :=
  MvPolynomial.funext fun x ↦ by simp only [eval_linearPullback,LinearEquiv.coe_toLinearMap,e.apply_symm_apply]

theorem linearChangeIdeal_mem (e : Vec k n ≃ₗ[k] Vec k n) (I : Ideal (Poly k n)) (g : Poly k n) :
    linearPullback e.toLinearMap g ∈ linearChangeIdeal e I ↔ g ∈ I := by
  change linearPullback _ (linearPullback _ _) ∈ I ↔ _
  rw [pullback_cancel]

theorem linearChangeIdeal_points (e : Vec k n ≃ₗ[k] Vec k n) (I : Ideal (Poly k n)) (x : Vec k n) :
    x ∈ zeroLocus k (linearChangeIdeal e I) ↔ e x ∈ zeroLocus k I := by
  constructor
  · intro on g hg
    exact (eval_linearPullback e.toLinearMap x g).symm.trans (on _ ((linearChangeIdeal_mem e I g).mpr hg))
  · intro on g hg
    change eval x g = 0
    simpa only [eval_linearPullback,LinearEquiv.coe_toLinearMap,e.symm_apply_apply] using
      (show eval (e x) (linearPullback e.symm.toLinearMap g) = 0 from on _ hg)

theorem linearChangeIdeal_projective (e : Vec k n ≃ₗ[k] Vec k n) (I : Ideal (Poly k n))
    (hi : IsProjectiveIdeal I) : IsProjectiveIdeal (linearChangeIdeal e I) := by
  let J := linearChangeIdeal e I
  let : I.IsPrime := hi.2.1
  refine ⟨fun g hg t ↦ ?_,Ideal.comap_isPrime _ I,?_⟩
  · change linearPullback e.symm.toLinearMap (homogeneousComponent t g) ∈ I
    rw [← linearPullback_homogeneousComponent]
    exact hi.1 _ hg t
  · by_contra! all
    obtain ⟨j,out⟩ := hi.2.2
    apply out
    apply (linearChangeIdeal_mem e I (X j)).mp
    change aeval _ (X j) ∈ J
    rw [aeval_X]
    exact J.sum_mem fun i _ ↦ J.mul_mem_left _ (all i)

theorem linearChangeIdeal_hilbert (e : Vec k n ≃ₗ[k] Vec k n) (I : Ideal (Poly k n)) (t : ℕ) :
    hilbertFunction (linearChangeIdeal e I) t = hilbertFunction I t := by
  let J := linearChangeIdeal e I
  let ψ := (Ideal.Quotient.mkₐ k I).comp (linearPullback e.symm.toLinearMap)
  have eq : RingHom.ker ψ.toRingHom = J := Ideal.ext fun g ↦ Ideal.Quotient.eq_zero_iff_mem
  let L := Ideal.kerLiftAlg ψ
  let U := (homogeneousSubmodule (Fin n) k t).map (Ideal.Quotient.mkₐ k (RingHom.ker ψ.toRingHom)).toLinearMap
  let V := (homogeneousSubmodule (Fin n) k t).map (Ideal.Quotient.mkₐ k I).toLinearMap
  have image : U.map L.toLinearMap = V := by
    ext z
    constructor
    · rintro ⟨_,⟨g,hg,rfl⟩,rfl⟩
      exact ⟨_,homogeneous_linearPullback e.symm.toLinearMap hg,rfl⟩
    · rintro ⟨g,hg,rfl⟩
      let h := linearPullback e.toLinearMap g
      refine ⟨Ideal.Quotient.mk _ h,⟨h,homogeneous_linearPullback e.toLinearMap hg,rfl⟩,?_⟩
      exact congrArg (Ideal.Quotient.mk I) (pullback_cancel e g)
  let h : U ≃ₗ[k] U.map L.toLinearMap :=
    Submodule.equivMapOfInjective L.toLinearMap (Ideal.kerLiftAlg_injective ψ) U
  change hilbertFunction J t = _
  rw [← eq]
  change Module.finrank k U = Module.finrank k V
  rw [← image]
  exact h.finrank_eq

theorem linearChangeIdeal_dimDegree (e : Vec k n ≃ₗ[k] Vec k n) {I : Ideal (Poly k n)} {d δ : ℕ}
    (degree : DimDegree I d δ) : DimDegree (linearChangeIdeal e I) d δ := by
  obtain ⟨P,nonzero,dim,lead,T,eventual⟩ := degree
  exact ⟨P,nonzero,dim,lead,T,fun t ht ↦ (eventual t ht).trans
    (congrArg (Nat.cast : ℕ → ℚ) (linearChangeIdeal_hilbert e I t).symm)⟩

omit [Infinite k] in
theorem linearChangeIdeal_geometric (e : Vec k n ≃ₗ[k] Vec k n) {I : Ideal (Poly k n)}
    (geom : primeGeometric I) : primeGeometric (linearChangeIdeal e I) := by
  let ψ := (Ideal.Quotient.mkₐ k I).comp (linearPullback e.symm.toLinearMap)
  have eq : RingHom.ker ψ.toRingHom = linearChangeIdeal e I := Ideal.ext fun g ↦ Ideal.Quotient.eq_zero_iff_mem
  exact eq ▸ coordinateKernel_geometric I geom ψ

end DimensionGrowth
