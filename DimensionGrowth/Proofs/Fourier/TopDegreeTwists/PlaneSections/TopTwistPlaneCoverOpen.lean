/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.PlaneSections.TopTwistPlaneCover
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierGeometricCover
import Mathlib.RingTheory.Localization.BaseChange
import TauCeti.Algebra.MvPolynomial.PDeriv

/-! Integrality of the represented additive torsor persists on any
nonempty principal open and at the geometric generic point. -/

@[expose] public noncomputable section
open scoped Classical TensorProduct nonZeroDivisors
namespace DimensionGrowth
open ArtinSchreierTwist

theorem integralArtinSchreier_localization (k : Type) [Field k] [Fintype k]
    {A : Type} [CommRing A] [IsDomain A] [Algebra k A] (r : A) [IsDomain (Cover k r)]
    (M : Submonoid A) (regular : M ≤ A⁰) (S : Type) [CommRing S] [Algebra A S] [IsLocalization M S] :
    IsDomain (Cover k (algebraMap A S r)) := by
  let B := Cover k r
  let : Algebra B (S ⊗[A] B) := Algebra.TensorProduct.rightAlgebra
  let : Module.Free A B := Module.Free.of_basis (finiteEtale_fibre k A r).2.some
  have inj := FaithfulSMul.algebraMap_injective A B
  have good : Algebra.algebraMapSubmonoid B M ≤ B⁰ := by
    rintro _ ⟨a,ha,rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero ((map_ne_zero_iff _ inj).mpr (nonZeroDivisors.ne_zero (regular ha)))
  let : IsDomain (S ⊗[A] B) := IsLocalization.isDomain_of_le_nonZeroDivisors _ good
  let e := coverBaseChart (k := k) r (algebraMap A S r) rfl
  exact e.symm.injective.isDomain e.symm.toRingHom

namespace PlanePhaseCover
variable (k : Type) [Field k] [Fintype k] {K : Type} [Field K] [Infinite K] [Algebra k K]
  (G : Poly K 2)
set_option quotPrecheck false
local notation "A" => CoordinateRing G
local notation "Y" => coordinate G 1
local notation "δ" => Ideal.Quotient.mk (Ideal.span {G}) (MvPolynomial.pderiv 0 G)

theorem regular_cover_domain (irr : Irreducible G) (large : G.totalDegree < ringChar k)
    (finite : planePhaseFinite (affinePlaneZeros G)) (point : (affinePlaneZeros G).Nonempty) :
    IsDomain (Cover k (algebraMap A (Localization.Away δ) Y)) := by
  have derivNonzero := planeCurve_projection_partial G (by rwa [← Algebra.ringChar_eq k K]) finite point
  have pos : 0 < G.totalDegree :=
    (projectionDegrees k G large finite point).1.trans_le (MvPolynomial.degreeOf_le_totalDegree G 0)
  have nz : δ ≠ 0 := by
    intro zero
    have dv := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp zero)
    have ge := MvPolynomial.totalDegree_le_of_dvd_of_isDomain dv derivNonzero
    have lt := MvPolynomial.totalDegree_pderiv_le 0 G
    omega
  let : (Ideal.span {G}).IsPrime := (Ideal.span_singleton_prime irr.ne_zero).mpr irr.prime
  have deg := projectionDegrees k G large finite point
  let : IsDomain (Cover k Y) := cover_domain k G irr deg.1 deg.2
  exact integralArtinSchreier_localization k Y (.powers δ)
    (powers_le_nonZeroDivisors_of_noZeroDivisors nz) _

end PlanePhaseCover
end DimensionGrowth
