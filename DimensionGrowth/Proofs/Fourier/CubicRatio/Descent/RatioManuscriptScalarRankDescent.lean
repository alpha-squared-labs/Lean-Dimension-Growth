/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.Descent.RatioManuscriptTorusCutoff

/-! Pointwise scalar-rank and critical-lissity tests for the original
ratio ranks of the binary cubic and the determinant pencil. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.RatioLeray
open RatioChart CubicRatio EndpointOrthogonality BettiPhaseGraph DimensionGrowth.Fourier
  EllipticArtinSchreier KummerSign
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 200000
attribute [local irreducible] pencilPolynomial pencilNumerator pencilPhase
variable {k : Type} [Field k] [Fintype k]
local notation "K" => Alg k
local notation "R" => LaurentPolynomial (K)
local instance groundAlgebra : Algebra k (LaurentPolynomial (Alg k)) :=
  ((algebraMap (Alg k) (LaurentPolynomial (Alg k))).comp (algebraMap k (Alg k))).toAlgebra
local instance : IsScalarTower k (Alg k) (LaurentPolynomial (Alg k)) := IsScalarTower.of_algebraMap_eq' rfl
local notation "ι" => geometricCoefficientEmbedding
local notation "t" => (LaurentPolynomial.T 1 : R)
local notation "lift" F:arg => MvPolynomial.map (LaurentPolynomial.C : (K) →+* (R)) F
variable (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
section Binary
variable (U : k) (nz : U ≠ 0) (P : Poly k 2) (w : Vec (Alg k) 3)
local notation "a" => algebraMap k (K) U
local notation "S" => ratioTorusSource (a) false
local notation "r₀" => C (t) * (lift (geometric P)) +
  (C (LaurentPolynomial.C (w 0))*X 0 + C (LaurentPolynomial.C (w 1))*X 1 : Poly (R) 2)
local notation "F" v:arg => C (v:K) * geometric P + (C (w 0)*X 0 + C (w 1)*X 1 : Poly (K) 2)

include odd nt nz in
/-- Concentration above u on each nonzero scalar and finite-precision
lissity of the unpulled degree-u row kill every original total degree
from u+2 onward, at each nonzero ratio frequency. -/
theorem binaryRatio_rank_zero_of_scalarRanks_lisse (w₂ : w 2 ≠ 0) (degree : P.totalDegree ≤ 3)
    (M : TauCeti.Compactification (Spec.algebraMap (R) (Poly (R) 2)))
    (et : Algebra.Etale (Poly (R) 2) (Cover (1:Poly (R) 2))) (u : ℕ)
    (upper : ∀ q > u, q ≤ 4 → ∀ v : (Alg k)ˣ,
      referenceEtale.rank (geometricPolynomialPhase Set.univ (F v)) ψ 0 q = 0)
    (loc : signedRowLisse M (ι) ψ (r₀) 1 et u) (d : ℕ) (bound : u+2 ≤ d) :
    referenceEtale.rank (ratioPhase P U) ψ w d = 0 := by
  let := ratioTorusSource_domain (a) ((map_ne_zero _).mpr nz) (Deligne.geometricTwo_neZero odd).out false
  let N : TauCeti.Compactification (Spec.algebraMap (S) (Poly (S) 2)) := polynomialSpaceCompactification (S) 2
  apply binaryRatio_rank_zero_of_curveRows ψ P U nz w degree odd u N _ d bound
  intro et'
  exact binaryRatioCutoff_of_scalarRanks_lisse (a) ((map_ne_zero _).mpr nz) ψ odd nt (geometric P) w w₂
    M N et et' u upper loc

end Binary

section Determinant
variable (U : Alg k) (nz : U ≠ 0) (c : Bool) (P : Pencil (Alg k) 6) (ν : Vec (Alg k) 6)
    (l : Vec (Alg k) 2) (κ : Alg k)
local notation "S" => ratioTorusSource U c
local notation "D" => (pencilPolynomial P).det
local notation "d₀" => lift (D)
local notation "d₁" => MvPolynomial.map (algebraMap (K) (S)) (D)
local notation "A₀" => Localization.Away (d₀)
local notation "A₁" => Localization.Away (d₁)
local notation "j₀" => algebraMap (Poly (R) 2) (A₀)
local notation "r₀" => chartFraction (d₀) (C (t) * (lift (pencilNumerator P ν l)))
local notation "orig" => ratioPullback (dilation (determinantPencilFibre (k:=k) P ν l)) U κ c

include odd nt nz in
/-- The same pointwise test on either determinant chart yields the rank
cutoff for the public ratio pullback with its original quadratic sign. -/
theorem determinantRatio_rank_zero_of_scalarRanks_lisse (hκ : κ ≠ 0) (hd : (pencilPolynomial P).det ≠ 0)
    [Nontrivial (A₀)] (M : TauCeti.Compactification (determinantTorusProjection P))
    (et : Algebra.Etale (A₀) (Cover ((j₀) (d₀)))) (u : ℕ)
    (upper : ∀ q > u, q ≤ 4 → ∀ v : (Alg k)ˣ,
      referenceEtale.rank (dilation (determinantPencilFibre P ν l)) ψ ![(v:K)] q = 0)
    (loc : signedRowLisse M (ι) ψ (r₀) ((j₀) (d₀)) et u) (d : ℕ) (bound : u+2 ≤ d) :
    referenceEtale.rank (orig) ψ 0 d = 0 := by
  let := ratioTorusSource_domain U nz (Deligne.geometricTwo_neZero odd).out c
  let := determinantRatio_domain U nz c P odd hd
  let plane : TauCeti.Compactification (Spec.algebraMap (S) (Poly (S) 2)) := polynomialSpaceCompactification (S) 2
  let j := Spec.algebraMap (Poly (S) 2) (A₁)
  have : IsOpenImmersion j := IsOpenImmersion.of_isLocalization (d₁)
  let N := TauCeti.Compactification.ofHom (j ≫ plane.j) plane.p (f:=Spec.algebraMap (S) (A₁)) (by
    rw [Category.assoc,plane.obj.ι_π]
    exact chartProjection_eq (d₁))
  apply determinantRatio_rank_zero_of_curveRows U nz c ψ P ν l κ odd u N _ d bound
  intro h
  intro et'
  exact determinantRatioCutoff_of_scalarRanks_lisse U nz ψ odd nt c P ν l κ hκ h M N et et' u upper loc

end Determinant
end DimensionGrowth.RatioLeray
