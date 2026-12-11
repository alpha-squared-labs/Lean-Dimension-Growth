/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.ConeComponents
public import DimensionGrowth.Statements.Local
import DimensionGrowth.Proofs.Arithmetic.Heights.Projective.DescentHeight
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-! Over an infinite field, the vanishing ideal of a set invariant under
nonzero scalars is homogeneous. The prime of any component attaining an
upper dimension bound is a minimal prime, so that component is a cone. -/

@[expose] public noncomputable section
open MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [Infinite k] {n d : ℕ}
attribute [local instance] MvPolynomial.gradedAlgebra

private theorem scalarStable_homogeneousComponent {S : Set (Vec k n)}
    (scale : ∀ a : k, a≠0 → ∀ x∈S, a • x∈S) {f : Poly k n} (van : f∈vanishingIdeal k S)
    (t : ℕ) : homogeneousComponent t f∈vanishingIdeal k S := by
  classical
  intro x hx
  let T := Finset.range (f.totalDegree+1)
  by_cases ht : t∈T
  · let p := ∑ i∈T, Polynomial.monomial i (eval x (homogeneousComponent i f))
    have zero : p=0 := p.eq_zero_of_infinite_isRoot ((Set.finite_singleton (0:k)).infinite_compl.mono (by
      intro a na
      change p.eval a=0
      simp only [p,Polynomial.eval_finsetSum,Polynomial.eval_monomial]
      calc
        _ = ∑ i∈T, eval (a • x) (homogeneousComponent i f) := Finset.sum_congr rfl fun i _ ↦
          (mul_comm ..).trans ((homogeneousComponent_mem i f).eval_smul a x).symm
        _ = eval (a • x) f := by rw [←map_sum,show ∑ i∈T, homogeneousComponent i f=f from sum_homogeneousComponent f]
        _ = 0 := van _ (scale a na x hx)))
    have coeff := congrArg (fun q : Polynomial k ↦ q.coeff t) zero
    simpa [p,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,Finsupp.single_apply,ht] using coeff
  · have high : f.totalDegree<t := by simpa [T,Finset.mem_range,Nat.lt_succ_iff] using ht
    simp [homogeneousComponent_eq_zero t f high]

/-- A full-dimensional prime component is closed under all scalar dilations when the original
set is stable under multiplication by units. -/
theorem scalarStable_topComponent_closedCone {S C : Set (Vec k n)} (size : dimAtMost S d)
    (scale : ∀ a : k, a≠0 → ∀ x∈S, a • x∈S) (component : topComponent S C d) : closedCone C := by
  let I := vanishingIdeal k S
  let J := vanishingIdeal k C
  have span : I≤J := fun f hf x hx ↦ component.2.2.2 hx f hf
  have : J.IsPrime := component.2.1
  obtain ⟨P,prime,pj⟩ := Ideal.exists_minimalPrimes_le span
  have : P.IsPrime := prime.isPrime
  have dimJ : ringKrullDim (Poly k n ⧸ J)=d := component.2.2.1
  have upper : ringKrullDim (Poly k n ⧸ P) ≤ (d : WithBot ℕ∞) :=
    (ringKrullDim_le_of_surjective (Ideal.Quotient.factor prime.le)
      (Ideal.Quotient.factor_surjective _)).trans (affineDim_le_of_dimAtMost size)
  have eq : P=J := pj.antisymm (by
    intro f hf
    by_contra outside
    have drop := ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor pj)
      (Ideal.Quotient.factor_surjective _) (mem_nonZeroDivisors_of_ne_zero
        (show Ideal.Quotient.mk P f≠0 from fun h ↦ outside (Ideal.Quotient.eq_zero_iff_mem.mp h)))
      (show Ideal.Quotient.factor pj (Ideal.Quotient.mk P f)=0 from Ideal.Quotient.eq_zero_iff_mem.mpr hf)
    rw [dimJ] at drop
    exact Nat.not_succ_le_self d (by exact_mod_cast drop.trans upper))
  have homI : I.IsHomogeneous (homogeneousSubmodule (Fin n) k) := by
    intro t f hf
    change ((DirectSum.decompose (homogeneousSubmodule (Fin n) k) f t : _) : Poly k n)∈I
    rw [show ((DirectSum.decompose (homogeneousSubmodule (Fin n) k) f t : _) : Poly k n) =
      homogeneousComponent t f from decomposition.decompose'_apply f t]
    exact scalarStable_homogeneousComponent scale hf t
  have homJ := homogeneous_minimal_prime homI (eq ▸ prime)
  refine ⟨component.1,fun a x hx ↦ component.1.le ?_⟩
  exact homogeneous_zeroLocus_smul J (fun f hf t ↦ homogeneousComponent_mem_of_mem homJ hf t)
    (component.1.ge hx) a

end DimensionGrowth
