/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.PhaseComparisons.RatioCartesianDescent
public import DimensionGrowth.Proofs.Fourier.CubicRatio.Descent.RatioManuscriptPublicScalarRows
public import DimensionGrowth.Proofs.Fourier.CubicRatio.Descent.RatioManuscriptUpperDescent
public import DimensionGrowth.Proofs.Fourier.CubicRatio.Descent.RatioManuscriptRankCutoff

/-! The upper scalar rank assumptions and whole-torus lissity of the critical relative row suffice
for the binary cubic and regular six-variable pencil families. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.RatioLeray
open RatioChart CubicRatio EndpointOrthogonality EtaleCompactSections EtaleLinearHom BettiPhaseGraph DimensionGrowth.Fourier
  EllipticArtinSchreier KummerSign ArtinSchreierTwist.FiniteCoefficients BettiIncidenceBaseChange
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 150000
attribute [local irreducible] pencilPolynomial pencilNumerator pencilPhase

variable {k : Type} [Field k] [Fintype k]
  [Algebra k (LaurentPolynomial (Alg k))] [IsScalarTower k (Alg k) (LaurentPolynomial (Alg k))]
local notation "K" => Alg k
local notation "R" => LaurentPolynomial (K)
local notation "ι" => geometricCoefficientEmbedding
local notation "v₀" => (LaurentPolynomial.T 1 : R)
local notation "lift" F:arg => MvPolynomial.map (LaurentPolynomial.C : (K) →+* (R)) F
variable (U : Alg k) (nz : U ≠ 0) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)

section Binary
variable (P : Poly (Alg k) 2) (w : Vec (Alg k) 3)
local notation "S" => ratioTorusSource U false
local notation "α" => MvPolynomial.mapAlgHom (σ:=Fin 2) (IsScalarTower.toAlgHom k (R) (S))
local notation "β" => IsScalarTower.toAlgHom k (S) (Poly (S) 2)
local notation "r₀" => C (v₀) * (lift P) + (C (LaurentPolynomial.C (w 0))*X 0 + C (LaurentPolynomial.C (w 1))*X 1 : Poly (R) 2)

local notation "F" v:arg => C (v:K) * P + (C (w 0)*X 0 + C (w 1)*X 1 : Poly (K) 2)

include odd nz nt in
/-- For the original binary plane, public scalar ranks in the upper
degrees and lissity of the one critical torus row suffice for the full
Leray cutoff on λρ(1−ρ)=U. -/
theorem binaryRatioCutoff_of_scalarRanks_lisse [IsDomain (ratioTorusSource U false)] (w₂ : w 2 ≠ 0)
    (M : TauCeti.Compactification (Spec.algebraMap (R) (Poly (R) 2)))
    (N : TauCeti.Compactification (Spec.algebraMap (S) (Poly (S) 2)))
    (et : Algebra.Etale (Poly (R) 2) (Cover (1:Poly (R) 2)))
    (et' : Algebra.Etale (Poly (S) 2) (Cover (1:Poly (S) 2))) (u : ℕ)
    (upper : ∀ q > u, q ≤ 4 → ∀ v : (Alg k)ˣ,
      referenceEtale.rank (geometricPolynomialPhase Set.univ (F v)) ψ 0 q = 0)
    (loc : signedRowLisse M (ι) ψ (r₀) 1 et u) :
    ratioSurfaceRowCutoff U nz false N ψ (binaryLinePhase U P w) 1 et' u := by
  let := Deligne.geometricTwo_neZero odd
  let f := Spec.algebraMap (R) (Poly (R) 2)
  have : LocallyOfFiniteType f := (HasRingHomProperty.Spec_iff (P:=@LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)
  have high (q : ℕ) (hq : q ∈ Set.Ioc u 4) : signedRowVanishes M (ι) ψ (r₀) 1 et q := by
    apply binaryTorusRow_of_scalarRanks (ι) ψ odd P w M et q
    intro a
    obtain ⟨L,sg,rank⟩ := binaryPolynomial_scalarRanks (F a) odd ψ
    exact ⟨L,sg,(rank q).symm.trans (upper q hq.1 hq.2 a)⟩
  obtain ⟨van,critical⟩ := cartesianRatio_curveRows U (w 2) false (α) (β) f M
    (binaryPlane_cartesian U false) N (ι) ψ (r₀) 1 et nz w₂ odd nt u (Set.Ioc u 4) high loc
    (binaryLinePhase U P w) 1 (binaryTorusCoordinates U P w) (map_one (α)) et'
  exact ⟨fun q hq h4 ↦ van q ⟨hq,h4⟩,critical⟩

end Binary
section Determinant
variable (c : Bool) (P : Pencil (Alg k) 6) (ν : Vec (Alg k) 6) (l : Vec (Alg k) 2) (κ : Alg k)
local notation "S" => ratioTorusSource U c
local notation "d₀" => lift (pencilPolynomial P).det
local notation "d₁" => MvPolynomial.map (algebraMap (K) (S)) (pencilPolynomial P).det
local notation "A₀" => Localization.Away (d₀)
local notation "A₁" => Localization.Away (d₁)
local notation "j₀" => algebraMap (Poly (R) 2) (A₀)
local notation "j₁" => algebraMap (Poly (S) 2) (A₁)
local notation "β" => IsScalarTower.toAlgHom k (S) (A₁)
local notation "r₀" => chartFraction (d₀) (C (v₀) * (lift (pencilNumerator P ν l)))
local notation "r₁" => chartFraction (d₁) (C (lambda U c : S) * MvPolynomial.map (algebraMap (K) (S)) (pencilNumerator P ν l)) +
  (j₁) (C (algebraMap (K) (S) (-κ)*rho U c))

local notation "α" => determinantChangeAlg (k:=k) U c P

include odd nz nt in
/-- The same criterion on each determinant chart keeps the original
quadratic sign and the same numerator and determinant on every scalar
fibre. -/
theorem determinantRatioCutoff_of_scalarRanks_lisse [IsDomain (ratioTorusSource U c)]
    (hκ : κ ≠ 0) (hd : (pencilPolynomial P).det ≠ 0) [Nontrivial (A₀)] [Nontrivial (A₁)]
    (M : TauCeti.Compactification (determinantTorusProjection P))
    (N : TauCeti.Compactification (Spec.algebraMap (S) (A₁)))
    (et : Algebra.Etale (A₀) (Cover ((j₀) (d₀)))) (et' : Algebra.Etale (A₁) (Cover ((j₁) (d₁)))) (u : ℕ)
    (upper : ∀ q > u, q ≤ 4 → ∀ v : (Alg k)ˣ,
      referenceEtale.rank (dilation (determinantPencilFibre P ν l)) ψ ![(v:K)] q = 0)
    (loc : signedRowLisse M (ι) ψ (r₀) ((j₀) (d₀)) et u) :
    ratioSurfaceRowCutoff U nz c N ψ (r₁) ((j₁) (d₁)) et' u := by
  let := Deligne.geometricTwo_neZero odd
  have : LocallyOfFiniteType (determinantTorusProjection P) := by
    have : IsOpenImmersion (Spec.algebraMap (Poly (R) 2) (A₀)) := IsOpenImmersion.of_isLocalization (d₀)
    exact inferInstanceAs (LocallyOfFiniteType (Spec.algebraMap (Poly (R) 2) (A₀) ≫ Spec.algebraMap (R) (Poly (R) 2)))
  have : QuasiCompact (determinantTorusProjection P) :=
    inferInstanceAs (QuasiCompact (Spec.algebraMap (Poly (R) 2) (A₀) ≫ Spec.algebraMap (R) (Poly (R) 2)))
  have : IsSeparated (determinantTorusProjection P) :=
    inferInstanceAs (IsSeparated (Spec.algebraMap (Poly (R) 2) (A₀) ≫ Spec.algebraMap (R) (Poly (R) 2)))
  have co := determinantTorusChange_coefficients U c P ν l κ
  have := Localization.Away.isDomain hd
  have high (q : ℕ) (hq : q ∈ Set.Ioc u 4) : signedRowVanishes M (ι) ψ (r₀) ((j₀) (d₀)) et q := by
    apply principalTorusRow_of_scalarRanks (ι) ψ odd (pencilPolynomial P).det (pencilNumerator P ν l) hd M et q
    intro a
    obtain ⟨L,sg,rank⟩ := determinantDilation_scalarRanks P ν l hd a odd ψ
    exact ⟨L,sg,(rank q).symm.trans (upper q hq.1 hq.2 a)⟩
  obtain ⟨van,critical⟩ := cartesianRatio_curveRows U κ c (α) (β) (determinantTorusProjection P) M
    (determinantTorusChange_cartesian U c P) N (ι) ψ (r₀) ((j₀) (d₀)) et nz hκ odd nt u
    (Set.Ioc u 4) high loc (r₁) ((j₁) (d₁)) co.2 co.1 et'
  exact ⟨fun q hq h4 ↦ van q ⟨hq,h4⟩,critical⟩

end Determinant
end DimensionGrowth.RatioLeray
