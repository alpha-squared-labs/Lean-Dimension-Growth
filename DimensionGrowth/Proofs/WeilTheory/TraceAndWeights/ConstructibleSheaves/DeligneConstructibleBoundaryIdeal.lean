/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleResidueFunctions
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleOpenChart
import all DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleStrata
import all DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleGraphStrata
import all DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DelignePolynomialGaloisDescent

/-! The full boundary of a constructible support has an intrinsic quotient
ideal. Its complement in the reduced closure is exactly the interior used
in the shared compact model; the defining ideal descends to the parameter
field. -/
@[expose] public noncomputable section
open MvPolynomial AlgebraicGeometry CategoryTheory Topology
namespace DimensionGrowth.Deligne
open FourierConstructibleCurve
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def geometricBoundary {K : Type} [Field K] {n : ℕ} (S : Set (Vec K n)) :=
  zeroLocus K (vanishingIdeal K S) \ S

/-- Polynomial equations over the parameter field for the closure of the
boundary inside the affine closure of the original domain. -/
def residueBoundaryIdeal {k : Type} [Field k] {m n : ℕ} (A : Phase k m n) (t : Vec (Alg k) m) :
    Ideal (Poly (parameterResidueField t) n) :=
  (vanishingIdeal (Alg k) (geometricBoundary (A.domain t))).comap (MvPolynomial.map (algebraMap (parameterResidueField t) (Alg k)))

theorem residueBoundaryIdeal_map {k : Type} [Field k] [Fintype k] {m n : ℕ}
    (A : Phase k m n) (t : Vec (Alg k) m) (desc : A.definedOver) :
    (residueBoundaryIdeal A t).map (MvPolynomial.map (algebraMap (parameterResidueField t) (Alg k))) =
      vanishingIdeal (Alg k) (geometricBoundary (A.domain t)) := by
  let F := parameterResidueField t
  let Ω := Alg k
  let D := geometricBoundary (A.domain t)
  let : IsAlgClosure F Ω := ⟨inferInstance,Algebra.IsAlgebraic.tower_top (K := k) (A := Ω) F⟩
  have stable (σ : Ω ≃ₐ[F] Ω) (x : Vec Ω n) := (residueFibre_stable A desc t σ x).1
  have bd (σ : Ω ≃ₐ[F] Ω) x : x ∈ D → extendVec σ.toRingHom x ∈ D :=
    fun h ↦ ⟨(closure_stable stable σ x).mpr h.1,fun hs ↦ h.2 ((stable σ x).mp hs)⟩
  apply galoisStableIdeal_descends
  intro σ
  let J := vanishingIdeal Ω D
  have conj (τ : Ω ≃ₐ[F] Ω) (f : Poly Ω n) (hf : f ∈ J) : MvPolynomial.map τ.toRingHom f ∈ J :=
    conjugate_represents D (fun _ ↦ 0) bd (by simp) hf τ
  apply le_antisymm (Ideal.map_le_iff_le_comap.mpr (fun _ ↦ conj σ _))
  intro f hf
  let e := MvPolynomial.mapEquiv (Fin n) σ.toRingEquiv
  have h := Ideal.mem_map_of_mem e.toRingHom (conj σ.symm f hf)
  exact e.apply_symm_apply f ▸ h

/-- The closed complement is represented on all scheme points, including
the non-closed primes of positive-dimensional components. -/
theorem geometricBoundaryIdeal_map {k : Type} [Field k] {n : ℕ}
    {S : Set (Vec (Alg k) n)} {v : Vec (Alg k) n → Alg k} (M : ConstructiblePhaseModel (k := k) S v) :
    (vanishingIdeal (Alg k) (geometricBoundary S)).map (Ideal.Quotient.mk (vanishingIdeal (Alg k) S)) =
      PrimeSpectrum.vanishingIdeal M.locusᶜ := by
  let Ω := Alg k
  let I := vanishingIdeal Ω S
  let D := geometricBoundary S
  let J := PrimeSpectrum.vanishingIdeal M.locusᶜ
  let π := Ideal.Quotient.mk I
  have comap : J.comap π = vanishingIdeal Ω D := by
    ext f
    constructor
    · intro hf x hx
      let z : zeroLocus Ω I := ⟨x,hx.1⟩
      have off : affinePoint S z ∉ M.locus := fun h ↦ hx.2 ((M.membership z).mp h)
      exact (PrimeSpectrum.mem_vanishingIdeal (t := M.locusᶜ) (f := π f)).mp hf _ off
    · intro hf
      change π f ∈ PrimeSpectrum.vanishingIdeal M.locusᶜ
      rw [PrimeSpectrum.mem_vanishingIdeal]
      have subset : M.locusᶜ ⊆ (PrimeSpectrum.basicOpen (π f) : Set _)ᶜ := by
        apply fourierSchemeDomain_subset_of_closedPoints S M.constructible.compl (PrimeSpectrum.isConstructible_basicOpen (f := π f)).compl
        intro z hz
        have off : z.val ∉ S := fun hs ↦ hz ((M.membership z).mpr hs)
        exact not_not.mpr (hf z.val ⟨z.property,off⟩)
      exact fun p hp ↦ not_not.mp (subset hp)
  rw [← comap]
  exact Ideal.map_comap_of_surjective π Ideal.Quotient.mk_surjective J

/-- The open defined by the complement of an ideal on an arbitrary chart. -/
def equationExterior {C B : Type} [CommRing C] [CommRing B] (φ : C →+* B) (J : Ideal C) : (Spec (.of B)).Opens :=
  ⟨_,(PrimeSpectrum.isClosed_zeroLocus (J.map φ : Set B)).isOpen_compl⟩

theorem actualInterior_eq_boundaryExterior {k : Type} [Field k] {n : ℕ}
    {S : Set (Vec (Alg k) n)} {v : Vec (Alg k) n → Alg k} (M : ConstructiblePhaseModel (k := k) S v) :
    M.interiorOpen = equationExterior (Ideal.Quotient.mk (vanishingIdeal (Alg k) S))
      (vanishingIdeal (Alg k) (geometricBoundary S)) := by
  apply SetLike.coe_injective
  change interior M.locus = (PrimeSpectrum.zeroLocus _ )ᶜ
  rw [geometricBoundaryIdeal_map M,PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure,interior_eq_compl_closure_compl]

end DimensionGrowth.Deligne
