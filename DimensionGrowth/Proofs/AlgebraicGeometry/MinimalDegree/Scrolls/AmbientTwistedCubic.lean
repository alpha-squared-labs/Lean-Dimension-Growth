/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.HilbertFunctions.Hypersurface
import TauCeti.RingTheory.MvPolynomial.Finrank

/-! The ideal of a twisted cubic expressed in any choice of its four
projective coordinates. The powers of the binary cubics span every
binary piece of degree divisible by three. -/

public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth

variable {k : Type} [Field k]

/-- The homogeneous coordinate ideal of the third Veronese of the
projective line. A basis of binary cubics allows every projective
coordinate frame on the target. -/
def twistedCubicIdeal (b : Basis (Fin 4) k (homogeneousSubmodule (Fin 2) k 3)) :
    Ideal (Poly k 4) := RingHom.ker (aeval (fun i ↦ (b i).val)).toRingHom

attribute [local instance] MvPolynomial.gradedAlgebra

theorem twistedCubicIdeal_graded (b : Basis (Fin 4) k (homogeneousSubmodule (Fin 2) k 3)) :
    (twistedCubicIdeal b).IsHomogeneous (homogeneousSubmodule (Fin 4) k) := by
  classical
  let A (i : Fin 4) := (b i).val
  intro t p hp
  change aeval A p=0 at hp
  rw [show ((DirectSum.decompose (homogeneousSubmodule (Fin 4) k) p t) : Poly k 4)=
      homogeneousComponent t p from decomposition.decompose'_apply p t]
  change aeval A (homogeneousComponent t p)=0
  by_cases ht : t≤p.totalDegree
  · have sum := congrArg (fun f : Poly k 4 ↦ homogeneousComponent (3*t) (aeval A f))
      (sum_homogeneousComponent p)
    simp only [map_sum,hp,map_zero] at sum
    rw [Finset.sum_eq_single t] at sum
    · simpa only [homogeneousComponent_eq_self ((homogeneousComponent_mem t p).aeval A
        (fun i ↦ (b i).property))] using sum
    · intro j _ neq
      rw [homogeneousComponent_of_mem ((homogeneousComponent_mem j p).aeval A
        (fun i ↦ (b i).property)),ite_eq_right (by omega)]
    · exact fun miss ↦ (miss (Finset.mem_range.mpr (Nat.lt_succ_of_le ht))).elim
  · rw [homogeneousComponent_eq_zero _ _ (Nat.lt_of_not_ge ht),map_zero]

/-- The actual degree-`t` piece of the homogeneous coordinate ring of
a twisted cubic has dimension `3t+1`, including degree zero. -/
theorem twistedCubicIdeal_hilbertFunction (b : Basis (Fin 4) k (homogeneousSubmodule (Fin 2) k 3))
    (t : ℕ) : hilbertFunction (twistedCubicIdeal b) t=3*t+1 := by
  let A := homogeneousSubmodule (Fin 4) k
  let B := homogeneousSubmodule (Fin 2) k
  let f := aeval (R:=k) (fun i ↦ (b i).val)
  have one : (A 1).map f.toLinearMap=B 3 := by
    change (homogeneousSubmodule (Fin 4) k 1).map f.toLinearMap=B 3
    rw [homogeneousSubmodule_one_eq_span_X,Submodule.map_span,←Set.range_comp]
    have coord : (f.toLinearMap ∘ X)=(B 3).subtype ∘ b := funext fun i ↦ aeval_X ..
    rw [coord,Set.range_comp,←Submodule.map_span,b.span_eq,Submodule.map_top,Submodule.range_subtype]
  have image : (A t).map f.toLinearMap=B (3*t) := by
    rw [show A t=(A 1)^t from (homogeneousSubmodule_one_pow k t).symm,
      Submodule.map_pow,one,show B 3=(B 1)^3 from (homogeneousSubmodule_one_pow k 3).symm,←pow_mul]
    exact homogeneousSubmodule_one_pow k _
  let π := (Ideal.Quotient.mkₐ k (twistedCubicIdeal b)).toLinearMap.comp (A t).subtype
  let φ := f.toLinearMap.comp (A t).subtype
  have ker : π.ker=φ.ker := by
    ext p
    exact Ideal.Quotient.eq_zero_iff_mem
  have πrange : π.range=(A t).map (Ideal.Quotient.mkₐ k (twistedCubicIdeal b)).toLinearMap :=
    (LinearMap.range_comp _ _).trans (congrArg (Submodule.map _) (A t).range_subtype)
  have φrange : φ.range=B (3*t) :=
    (LinearMap.range_comp _ _).trans ((congrArg (Submodule.map _) (A t).range_subtype).trans image)
  have dim := π.finrank_range_add_finrank_ker
  have dim' := φ.finrank_range_add_finrank_ker
  rw [πrange] at dim
  rw [φrange,show finrank k (B (3*t))=3*t+1 from TauCeti.finrank_homogeneousSubmodule_fin_two ..] at dim'
  change hilbertFunction (twistedCubicIdeal b) t+finrank k π.ker=_ at dim
  rw [ker] at dim
  omega

end DimensionGrowth
