/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.GeometricModels.FiniteModels.FourierNonreducedFamilyRanks
public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierIntegralSectionCompactSums
public import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.FourierEmptyClosedFamilyRank

/-! The compact Betti bound for every algebraic fibre of a closed
equation family needs no reducedness condition or graph-square certificate. -/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Stacks.EtaleCohomology MvPolynomial
namespace DimensionGrowth.Fourier
open BettiPhaseGraph EllipticArtinSchreier KummerSign
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

theorem nonreducedClosedFibres_uniformBetti (ι : Coeff →+* ℂ) (n c d : ℕ) : ∃ C p₀ : ℕ,
    ∀ (k : Type) [Field k] [Fintype k] (A : Type) [CommRing A] [Algebra k A] (φ : A →ₐ[k] Alg k)
      (I : Ideal (Poly A n)) [Nontrivial (Poly A n ⧸ I)] (F H : Poly A n) (et : Algebra.Etale _ (Cover (Ideal.Quotient.mk I H))),
    let S := zeroLocus (Alg k) (I.map (MvPolynomial.map φ.toRingHom))
    let f := MvPolynomial.map φ.toRingHom F
    let h := MvPolynomial.map φ.toRingHom H
    let π := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ Spec.algebraMap A (Poly A n)
    ∀ (J : CompactificationOf (Over.mk π)) (Jp : CompactificationOf (Over.mk (𝟙 (Spec (.of (Alg k)))))) (ψ : AddChar k ℂ),
    p₀ < ringChar k → ringChar k≠2 → ψ≠1 → complexity S c → f.totalDegree≤d → h.totalDegree≤d →
    (∀ x ∈ S, MvPolynomial.eval x h ≠ 0) →
    let rk := signedDirectImageSectionRank ι ψ (Ideal.Quotient.mk I F) (Ideal.Quotient.mk I H) et π J
      (Spec.map (CommRingCat.ofHom φ.toRingHom)) (𝟙 _) Jp
    (∑ i ∈ Finset.range (2*n+1), rk (i:ℕ)) ≤ C ∧ ∀ i : ℕ, i>2*n → rk i = 0 := by
  obtain ⟨C,p₀,est⟩ := signedPolynomialCompactSums ι n c d
  refine ⟨C,p₀,fun k _ _ A _ _ φ I _ F H et J Jp ψ good odd nt cx df dh nz ↦ ?_⟩
  let S := zeroLocus (Alg k) (I.map (MvPolynomial.map φ.toRingHom))
  let f := MvPolynomial.map φ.toRingHom F
  let h := MvPolynomial.map φ.toRingHom H
  let π := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ Spec.algebraMap A (Poly A n)
  let rk := signedDirectImageSectionRank ι ψ (Ideal.Quotient.mk I F) (Ideal.Quotient.mk I H) et π J (Spec.map (CommRingCat.ofHom φ.toRingHom)) (𝟙 _) Jp
  by_cases empty : ¬ S.Nonempty
  · have vanish (i : ℕ) : rk i = 0 :=
      emptyClosedFamily_signedRank φ I F H ι ψ et J Jp (Set.not_nonempty_iff_eq_empty.mp empty) i
    change (∑ i ∈ Finset.range (2*n+1), rk (i:ℕ)) ≤ C ∧ ∀ i : ℕ, i>2*n → rk i = 0
    simp only [vanish,Finset.sum_const_zero,Nat.zero_le,implies_true,and_self]
  have pt := not_not.mp empty
  let T := geometricPolynomialPhaseWithUnit S f (fun x ↦ MvPolynomial.eval x h)
  let M := polynomialConstructibleModel (k:=k) S f ⟨c,cx⟩ pt
  let N := polynomialConstructibleModel (k:=k) S h ⟨c,cx⟩ pt
  have each (i : ℕ) : rk i = Module.finrank Coeff (geometricWeightedPolynomialCompactModule S f h ⟨c,cx⟩ nz odd ι ψ i) :=
    (nonreducedClosedFamily_signedRank φ I F H ι ψ et J Jp odd pt nz i).trans
      ((geometricRanks_signedModel referenceEtaleGraphSeed ι T ψ 0 M N cx odd nz i).symm.trans
        (ranks_of_representatives referenceEtaleGraphSeed ι T 0 f h (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ⟨c,cx⟩ nz odd ψ i))
  change (∑ i ∈ Finset.range (2*n+1), rk (i:ℕ)) ≤ C ∧ ∀ i : ℕ, i>2*n → rk i = 0
  simpa only [each] using est k S f h cx nz odd ψ good df dh nt
end DimensionGrowth.Fourier
