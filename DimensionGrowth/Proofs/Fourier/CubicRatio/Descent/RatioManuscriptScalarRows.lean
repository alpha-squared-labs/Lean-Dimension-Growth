/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CubicRatio.Descent.RatioScalarChartCoordinates
public import DimensionGrowth.Proofs.Fourier.CubicRatio.Tori.RatioTorusScalarCompactRows

/-! The actual upper compact rows of the binary and determinant ratio
families are tested on the nonzero scalars in one algebraically closed field. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial
namespace DimensionGrowth.RatioLeray
open BettiPhaseGraph EllipticArtinSchreier KummerSign EtaleCompactSections
  ArtinSchreierTwist.FiniteCoefficients RatioChart CubicRatio
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 160000
variable {k K : Type} [Field k] [Fintype k] [Field K] [IsAlgClosed K] [Algebra k K]
    [Algebra k (LaurentPolynomial K)] [IsScalarTower k K (LaurentPolynomial K)]
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (odd : ringChar k ≠ 2)
local notation "R" => LaurentPolynomial K
local notation "T₁" => (LaurentPolynomial.T 1 : R)
local notation "ev" v:arg => LaurentPolynomial.eval₂ (algebraMap K K) v
local notation "lift" F:arg => MvPolynomial.map (LaurentPolynomial.C : K →+* (R)) F
local instance (K : Type) [Field K] : IsNoetherianRing (LaurentPolynomial K) :=
  IsLocalization.isNoetherianRing (Submonoid.powers (Polynomial.X : Polynomial K)) _ inferInstance
local notation "bin" P:arg w:arg => C (T₁) * (lift P) + (C (LaurentPolynomial.C (w 0))*X 0 + C (LaurentPolynomial.C (w 1))*X 1 : Poly (R) 2)
local notation "bin₁" P:arg w:arg v:arg => C (v:K) * P + (C (w 0)*X 0 + C (w 1)*X 1 : Poly K 2)

include odd in
/-- On the binary plane the only input is the original compact rank of
λP+w₀x₀+w₁x₁ at each nonzero scalar. -/
theorem binaryTorusRow_of_scalarRanks (P : Poly K 2) (w : Vec K 3) (J : TauCeti.Compactification (Spec.algebraMap (R) (Poly (R) 2)))
    (et : Algebra.Etale (Poly (R) 2) (Cover (1:Poly (R) 2))) (q : ℕ)
    (van : ∀ v : Kˣ, ∃ (L : TauCeti.Compactification (Spec.algebraMap K (Poly K 2))) (et₁ : Algebra.Etale (Poly K 2) (Cover (1:Poly K 2))),
      compactTowerRank L.j (signedTower (k:=k) (bin₁ P w v) 1 et₁) ι ψ q = 0) :
    signedRowVanishes J ι ψ (bin P w) 1 et q := by
  let f := Spec.algebraMap (R) (Poly (R) 2)
  have : LocallyOfFiniteType f := (HasRingHomProperty.Spec_iff (P:=@LocallyOfFiniteType)).mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : IsIntegrallyClosed (Poly (R) 2) := scalarTorusPlane_normal K 2
  have : IsNormal (Spec (.of (Poly (R) 2))) := isNormal_spec_of_isIntegrallyClosed _
  let a (v : Kˣ) := MvPolynomial.mapAlgHom (σ:=Fin 2) (scalarTorusEval (k:=k) v)
  apply torusSignedRow_of_affineScalarRanks f J ι ψ (bin P w) 1 isUnit_one et odd q
    (Ω:=K) (S:=fun _ ↦ Poly K 2) a (fun _ ↦ Spec.algebraMap K (Poly K 2)) _
    (fun v ↦ bin₁ P w v) (fun _ ↦ 1) (fun v ↦ binaryTorusScalar_phase P w v) (fun v ↦ map_one (a v)) van
  intro v
  exact (isPullback_SpecMap_of_isPushout _ _ _ _
    (Stacks.AlgebraicGeometry.ProjBaseChange.isPushout_mvPolynomial_map (ev v) (Fin 2))).flip

variable (D N : Poly K 2)
local notation "A₀" => Localization.Away (lift D)
local notation "A₁" => Localization.Away D
local notation "j₀" => algebraMap (Poly (R) 2) (A₀)
local notation "j₁" => algebraMap (Poly K 2) (A₁)

include odd in
/-- On the nonempty determinant chart the rank test retains the original
denominator as its quadratic character and the regular phase λN/D. -/
theorem principalTorusRow_of_scalarRanks (nz : D ≠ 0)
    [Nontrivial (Localization.Away (MvPolynomial.map (LaurentPolynomial.C : K →+* (R)) D))]
    [Nontrivial (Localization.Away D)] (J : TauCeti.Compactification (chartProjection (lift D)))
    (et : Algebra.Etale (A₀) (Cover ((j₀) (lift D)))) (q : ℕ)
    (van : ∀ v : Kˣ, ∃ (L : TauCeti.Compactification (Spec.algebraMap K (A₁))) (et₁ : Algebra.Etale (A₁) (Cover ((j₁) D))),
      compactTowerRank L.j (signedTower (k:=k) (chartFraction D (C (v:K)*N)) ((j₁) D) et₁) ι ψ q = 0) :
    signedRowVanishes J ι ψ (chartFraction (lift D) (C (T₁)*(lift N))) ((j₀) (lift D)) et q := by
  have nonzero : (lift D) ≠ 0 := fun h ↦ nz (by
    rw [←scalarTorusPolynomial_eval (1:Kˣ) D,h,map_zero])
  have := Localization.Away.isDomain nonzero
  have : IsIntegrallyClosed (Poly (R) 2) := scalarTorusPlane_normal K 2
  have : IsIntegrallyClosed (A₀) := isIntegrallyClosed_of_isLocalization (A₀) (Submonoid.powers (lift D))
    (powers_le_nonZeroDivisors_of_noZeroDivisors nonzero)
  have : IsNormal (Spec (.of (A₀))) := isNormal_spec_of_isIntegrallyClosed _
  have : IsOpenImmersion (Spec.algebraMap (Poly (R) 2) (A₀)) := IsOpenImmersion.of_isLocalization (lift D)
  have : LocallyOfFiniteType (Spec.algebraMap (R) (Poly (R) 2)) := (HasRingHomProperty.Spec_iff (P:=@LocallyOfFiniteType)).mpr
    (RingHom.finiteType_algebraMap.mpr inferInstance)
  exact torusSignedRow_of_affineScalarRanks (chartProjection (lift D)) J ι ψ _ _ (IsLocalization.Away.algebraMap_isUnit (lift D)) et odd q
    (Ω:=K) (S:=fun _ ↦ A₁) (principalTorusScalar (k:=k) D) (fun _ ↦ Spec.algebraMap K (A₁))
    (fun v ↦ principalTorusScalar_square (k:=k) v D) _ _ (fun v ↦ (principalTorusScalar_coefficients (k:=k) v D N).2)
    (fun v ↦ (principalTorusScalar_coefficients (k:=k) v D N).1) van

end DimensionGrowth.RatioLeray
