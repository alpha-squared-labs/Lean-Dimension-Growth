/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Normalization.FourierConstructibleSchemeDomain
public import DimensionGrowth.Proofs.Fourier.GeometricModels.GenericFibres.FourierComponentCurveCohomology

/-! A constructible subset and a polynomial value on its reduced affine
closure are both determined by their values on the geometric points. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial Topology
namespace DimensionGrowth
open FourierConstructibleCurve
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
section
variable {K : Type} [Field K] {n : ℕ} {S : Set (Vec K n)} {v : Vec K n → K}
local notation "I" => vanishingIdeal K S

theorem geometricPhase_class_unique (r s : Poly K n ⧸ I)
    (hr : ∀ x : zeroLocus K I, x.val ∈ S → evaluation S x r = v x.val)
    (hs : ∀ x : zeroLocus K I, x.val ∈ S → evaluation S x s = v x.val) : r = s := by
  obtain ⟨P,hP⟩ := Ideal.Quotient.mk_surjective (r - s)
  have mem : P ∈ I := by
    intro x hx
    let z : zeroLocus K I := ⟨x,zeroLocus_vanishingIdeal_le S hx⟩
    change evaluation S z (Ideal.Quotient.mk I P) = 0
    rw [hP,map_sub,hr z hx,hs z hx,sub_self]
  exact sub_eq_zero.mp (hP.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr mem))
end

variable {k : Type} [Field k] {n : ℕ}
local notation "Ω" => Alg k
variable (S : Set (Vec (Alg k) n)) (v : Vec (Alg k) n → Alg k)
local notation "I" => vanishingIdeal Ω S

structure ConstructiblePhaseModel where
  inhabitedDomain : S.Nonempty
  locus : Set (PrimeSpectrum (fourierComponentRing S))
  constructible : IsConstructible locus
  membership : ∀ x : zeroLocus Ω I, affinePoint S x ∈ locus ↔ x.val ∈ S
  phase : fourierComponentRing S
  evaluation_eq : ∀ x : zeroLocus Ω I, x.val ∈ S → evaluation S x phase = v x.val

variable {S v}

instance : Subsingleton (ConstructiblePhaseModel (k := k) S v) := by
  constructor
  intro M N
  have inc (A B : ConstructiblePhaseModel (k := k) S v) : A.locus ⊆ B.locus :=
    fourierSchemeDomain_subset_of_closedPoints S A.constructible B.constructible
      (fun x h ↦ (B.membership x).mpr ((A.membership x).mp h))
  have eqU := Set.Subset.antisymm (inc M N) (inc N M)
  have eqP := geometricPhase_class_unique M.phase N.phase M.evaluation_eq N.evaluation_eq
  cases M
  cases N
  congr

end DimensionGrowth
