/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzPencilGeometricFlat
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzPencilSingularLocus
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.RingTheory.Regular.IsSMulRegular

/-! Katz, Lemma 9, the geometrically integral case (H1).
The codimension-two condition (H2) on the fixed base makes every
fibre equation regular on the integral homogeneous coordinate ring. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth.Katz

variable {k : Type} [Field k] [IsAlgClosed k] {n d : ℕ}
  (I : Ideal (Poly k n)) [I.IsPrime] {H L : Poly k n}

/-- The fixed hyperplane cut cannot be contained in the H section:
cutting the cone by L costs at most one dimension. -/
theorem baseSection_not_divisible (origin : (0 : Vec k n) ∈ zeroLocus k I) (lin : eval 0 L = 0)
    (dim : affineDim (zeroLocus k I) = ↑(d+2))
    (base : dimAtMost {x | x ∈ zeroLocus k I ∧ eval x L = 0 ∧ eval x H = 0} d) :
    Ideal.Quotient.mk I H ∉ Ideal.span {Ideal.Quotient.mk I L} := by
  intro mem
  obtain ⟨w,eq⟩ := Ideal.mem_span_singleton.mp mem
  obtain ⟨W,rfl⟩ := Ideal.Quotient.mk_surjective w
  have rem : H - L*W ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub,map_mul,eq,sub_self])
  let O := vanishingIdeal k ({0} : Set (Vec k n))
  have through : I ≤ O := fun f hf ↦ (mem_vanishingIdeal_singleton_iff _ _).mpr (origin f hf)
  have l₀ : L ∈ O := (mem_vanishingIdeal_singleton_iff _ _).mpr lin
  obtain ⟨J,hJ,le,cut,lower⟩ := successiveCuts_dimension O [L] (by simpa using l₀) I inferInstance through
  have : J.IsPrime := hJ
  have sub : zeroLocus k J ⊆ {x | x ∈ zeroLocus k I ∧ eval x L = 0 ∧ eval x H = 0} := by
    intro x hx
    have hL := hx L (cut _ List.mem_cons_self)
    change eval x L = 0 at hL
    refine ⟨zeroLocus_anti_mono le hx,hL,?_⟩
    have hv := hx _ (le rem)
    change eval x (H - L*W) = 0 at hv
    simpa only [map_sub,map_mul,hL,zero_mul,sub_zero] using hv
  have upper := (affineDim_mono sub).trans (affineDim_le_of_dimAtMost base)
  rw [affineDim,IsPrime.vanishingIdeal_zeroLocus] at upper dim
  have bad := lower.trans (add_le_add_left upper 1)
  rw [dim] at bad
  exact (by exact_mod_cast (by omega : ¬d+2 ≤ d+1) : ¬((d+2:ℕ):WithBot ℕ∞) ≤ d+1) bad

/-- Under the integral-cone dimension hypotheses, the entire
coordinate pencil is flat over the geometric parameter line. -/
theorem integralPencil_flat (origin : (0 : Vec k n) ∈ zeroLocus k I) (lin : eval 0 L = 0)
    (dim : affineDim (zeroLocus k I) = ↑(d+2))
    (base : dimAtMost {x | x ∈ zeroLocus k I ∧ eval x L = 0 ∧ eval x H = 0} d) (G : Poly k n) :
    AlgebraicGeometry.Flat (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (parameterProjection (k := k)
      (Polynomial.C (Ideal.Quotient.mk I H) - Polynomial.X * Polynomial.C (Ideal.Quotient.mk I L) *
        Polynomial.C (Ideal.Quotient.mk I G))))) :=
  pencilChart_flat _ _ _ (pencilMember_regular (baseSection_not_divisible I origin lin dim base) _)

attribute [local instance] MvPolynomial.gradedAlgebra

omit [I.IsPrime] in
/-- The codimension-two fixed section forces every fibre equation to
miss every minimal prime of the cone, including cones with embedded primes. -/
theorem pencilMember_avoids_minimalPrimes
    (graded : I.IsHomogeneous (homogeneousSubmodule (Fin n) k))
    (dim : ∀ P ∈ I.minimalPrimes, affineDim (zeroLocus k P) = ↑(d+2))
    (lin : eval 0 L = 0)
    (base : dimAtMost {x | x ∈ zeroLocus k I ∧ eval x L = 0 ∧ eval x H = 0} d)
    (G : Poly k n) (t : k) (P : Ideal (Poly k n)) (hp : P ∈ I.minimalPrimes) :
    H - C t * L * G ∉ P := by
  let f := H - C t * L * G
  intro hf
  have : P.IsPrime := hp.isPrime
  have origin : (0 : Vec k n) ∈ zeroLocus k P := by
    intro g hg
    change eval 0 g = 0
    rw [eval_zero]
    by_contra nz
    have c := homogeneousComponent_mem_of_mem (homogeneous_minimal_prime graded hp) hg 0
    rw [homogeneousComponent_zero] at c
    exact hp.isPrime.ne_top (P.eq_top_of_isUnit_mem c ((isUnit_iff_ne_zero.mpr nz).map C))
  have cut := dimAtMost_subset (T := {x | x ∈ zeroLocus k I ∧ eval x L = 0 ∧ eval x H = 0})
    (S := {x | x ∈ zeroLocus k P ∧ eval x L = 0 ∧ eval x H = 0})
    (fun x hx ↦ ⟨zeroLocus_anti_mono hp.le hx.1,hx.2⟩) base
  have zero : Ideal.Quotient.mk P f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hf
  have div := baseSection_not_divisible P origin lin (dim P hp) cut
  apply div
  apply Ideal.mem_span_singleton.mpr
  use Ideal.Quotient.mk P (C t * G)
  simpa [f,map_sub,map_mul,sub_eq_zero,mul_left_comm,mul_assoc] using zero

omit [I.IsPrime] in
/-- For an equidimensional cone without embedded associated primes,
the same codimension-two test makes every member a nonzerodivisor,
including when the cone has nilpotents. -/
theorem pencilMember_regular_of_unmixed
    (graded : I.IsHomogeneous (homogeneousSubmodule (Fin n) k))
    (unmixed : associatedPrimes (Poly k n) (Poly k n ⧸ I) ⊆ I.minimalPrimes)
    (dim : ∀ P ∈ I.minimalPrimes, affineDim (zeroLocus k P) = ↑(d+2))
    (lin : eval 0 L = 0)
    (base : dimAtMost {x | x ∈ zeroLocus k I ∧ eval x L = 0 ∧ eval x H = 0} d)
    (G : Poly k n) (t : k) :
    Ideal.Quotient.mk I (H - C t * L * G) ∈ nonZeroDivisors (Poly k n ⧸ I) := by
  let f := H - C t * L * G
  have reg : IsSMulRegular (Poly k n ⧸ I) f := by
    by_contra bad
    have inside : f ∈ ⋃ P ∈ associatedPrimes (Poly k n) (Poly k n ⧸ I), (P : Set (Poly k n)) := by
      rwa [biUnion_associatedPrimes_eq_compl_regular]
    obtain ⟨P,assoc,hf⟩ := Set.mem_iUnion₂.mp inside
    exact pencilMember_avoids_minimalPrimes I graded dim lin base G t P (unmixed assoc) hf
  apply mem_nonZeroDivisors_iff_right.mpr
  intro x hx
  apply reg.right_eq_zero_of_smul
  change Ideal.Quotient.mk I f * x = 0
  exact (mul_comm ..).trans hx

end DimensionGrowth.Katz
