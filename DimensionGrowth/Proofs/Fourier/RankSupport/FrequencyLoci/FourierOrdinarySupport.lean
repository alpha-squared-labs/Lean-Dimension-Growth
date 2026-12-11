/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierSignedStratumCodimension
public import DimensionGrowth.Proofs.Fourier.LocalSystems.ConstructibleSheaves.FourierConstructibleRankCodimension

/-! The ordinary support clause of `Claim.perverseFourierInput` on the shared geometric
realization for bounded quadratic twists. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.Twists
open scoped Classical
open DimensionGrowth.Fourier BettiPhaseGraph ConstructiblePhaseModel EllipticArtinSchreier KummerSign
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {k : Type} [Field k] [Fintype k] {n p m b : ℕ} (T : Twists k p n m)
    (size : T.size b) (z : Vec (Alg k) p)
local notation "Ω" => Alg k
local notation "S" => T.domain z
local notation "A" => fourierComponentRing (S)
local notation "cx" => Exists.intro b (T.baseFibre_complexity size z)

include size in
/-- The nonvanishing locus for degree d has codimension at least d-e
for every admissible quadratic unit on an e-dimensional domain. -/
theorem weightedDomain_rankCodimension (base : EtaleData) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (odd : ringChar k ≠ 2) (nt : ψ ≠ 1) (fib : T.finiteFibres)
    (e d : ℕ) (dim : affineDim (S) = e) :
    codimAtLeast {w | (base.withGeometricRanks ι).rank T.family ψ (Fin.append z w) d ≠ 0} (d-e) := by
  classical
  by_cases one : ∀ y ∈ S, eval y (T.kummerUnitPolynomial z) = 1
  · exact T.constructibleDomain_rankCodimension size z base ι ψ odd nt fib
      (fun y hy ↦ (T.kummerUnitPolynomial_eval z y).symm.trans (one y hy)) e d dim
  by_cases low : d ≤ e
  · rw [Nat.sub_eq_zero_of_le low]
    exact Or.inr ⟨Nat.zero_le _,by simpa using (affineDim_mono (Set.subset_univ _)).trans_eq (affineDim_univ _)⟩
  let pt := inhabited_of_nontrivialUnit (S) (T.kummerUnitPolynomial z) one
  let U := polynomialConstructibleModel (S) (T.kummerUnitPolynomial z) (cx) pt
  let P := fun w ↦ polynomialConstructibleModel (S) (T.phasePolynomial z w) (cx) pt
  let nz := T.kummerUnitPolynomial_nonzero z size
  let := U.unitChart_nontrivial nz
  let := ((algebraMap Ω U.unitChart).comp (algebraMap k Ω)).toAlgebra
  let loc := algebraMap (A) U.unitChart
  let f := Spec.algebraMap (A) U.unitChart
  let D := fun w ↦ signedTower (k := k) (loc (P w).phase) (loc U.phase) (U.unitChartEtale odd nz)
  let C := U.unitCompactification odd
  obtain ⟨t,zs,_,_,sub,rule,sum⟩ := T.uniformSignedStratumRankSum size z pt base odd one
  let W := polynomialTestOpens (S) f t
  let part := fun (v : Fin t.card → Bool) (w : Vec Ω m) ↦
    if polynomialVanishingProfile t v ∈ zs then uncutStratumRank W C (D w) v d ι ψ else 0
  apply codimAtLeast_of_rankSum _ part (fun w ↦ sum w d ι ψ)
  intro v
  by_cases ok : polynomialVanishingProfile t v ∈ zs
  · have onSupport : {a | primePattern (S) t a = polynomialVanishingProfile t v} ⊆
        fourierSchemeDomain (S) (T.baseFibre_complexity size z) := by
      rw [primePattern_domain _ t _ zs sub rule]
      intro a h
      change primePattern (S) t a = polynomialVanishingProfile t v at h
      change primePattern (S) t a ∈ zs
      rwa [h]
    simpa only [part,ite_eq_left ok] using T.signedStratumRankCodimension size z pt ι ψ odd nt fib t v
      (fun y h ↦ (rule y).mpr (h.symm ▸ ok)) onSupport e d dim (by omega)
  · exact Or.inl (by simp [part,ok])

end DimensionGrowth.Twists
