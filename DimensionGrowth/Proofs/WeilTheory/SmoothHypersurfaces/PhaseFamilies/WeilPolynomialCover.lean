/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierTwistFullTorsor
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhasePoles
public import DimensionGrowth.Proofs.ExponentialSums.KloostermanSums.KloostermanPolynomialInfinity
import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveComponentOpen

/-! Geometric integrality at a pole of order prime to the characteristic.
All prime-field quotients of the full additive cover remain connected.
In particular this applies to the curve in Deligne, Weil I, (8.11),
after every extension of the constant field. -/
@[expose] public noncomputable section
open Polynomial
open scoped WithZero
namespace DimensionGrowth
open ArtinSchreierTwist KloostermanPolynomialCover

theorem artinSchreier_primeToPole_irreducible {K F : Type*} [Field K] [Field F] [Algebra K F]
    (v : Valuation F ℤᵐ⁰) [v.IsTrivialOn K] {p m : ℕ} [Fact p.Prime] [CharP F p]
    {f : F} (ord : v.ord f = -(m:ℤ)) (pos : 0 < m) (nd : ¬ p ∣ m) {a : K} (ha : a ≠ 0) (c : K) :
    Irreducible (X^p-X-C (algebraMap K F a*f+algebraMap K F c) : F[X]) := by
  have order := (fourierPhase_affinePoleOrder v (show v.ord f < 0 by omega) ha c).trans ord
  apply TauCeti.ArtinSchreier.irreducible_X_pow_sub_X_sub_C
  intro w
  apply (v.ne_pow_sub_self_of_ord_neg_of_not_dvd (Fact.out : p.Prime).one_lt (by rw [order]; omega) _ w).symm
  simpa only [order,dvd_neg,Int.natCast_dvd_natCast] using nd

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra k K]

/-- Every nonzero prime-field quotient of a polynomial phase with
prime-to-characteristic pole order is irreducible over the geometric function field. -/
theorem polynomialPhase_scalarQuotient_irreducible (P : K[X]) (pos : 0 < P.natDegree)
    (tame : ¬ ringChar k ∣ P.natDegree) (a : k) (nz : a ≠ 0) :
    Irreducible (X^(ringChar k)-X-C (algebraMap k (RatFunc K) a * value P) : (RatFunc K)[X]) := by
  let p := ringChar k
  let : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  let : CharP K p := (Algebra.charP_iff k K p).mp inferInstance
  let : CharP (RatFunc K) p := (Algebra.charP_iff K (RatFunc K) p).mp inferInstance
  rw [IsScalarTower.algebraMap_apply k K (RatFunc K) a]
  simpa only [map_zero,add_zero] using artinSchreier_primeToPole_irreducible (p := p)
    (infinity K) (infinity_polynomial_ord P) pos tame ((map_ne_zero (algebraMap k K)).mpr nz) (0:K)

/-- An embedding of the coordinate algebra in the rational function field
with a polynomial phase of reduced positive pole makes the q-cover integral. -/
theorem polynomialPhase_coverDomain_of_embedding {A : Type} [CommRing A] [IsDomain A]
    (i : A →+* RatFunc K) (inj : Function.Injective i) (r : A) (P : K[X]) (phase : i r = value P)
    (pos : 0 < P.natDegree) (tame : ¬ ringChar k ∣ P.natDegree) : IsDomain (Cover k r) := by
  let p := ringChar k
  let : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  let : Algebra (ZMod p) k := ZMod.algebra _ _
  apply topTwist_chartCover_isDomain (p := p) i inj r
  rw [phase]
  exact polynomialPhase_scalarQuotient_irreducible P pos tame

theorem polynomialPhase_coverDomain (P : K[X]) (pos : 0 < P.natDegree)
    (tame : ¬ ringChar k ∣ P.natDegree) : IsDomain (Cover k P) :=
  polynomialPhase_coverDomain_of_embedding (algebraMap K[X] (RatFunc K)) (IsFractionRing.injective ..) P P rfl pos tame

/-- Restriction to any nonempty principal open preserves the integral full cover. -/
theorem polynomialPhase_localizedCoverDomain (D P : K[X]) (nz : D ≠ 0) (pos : 0 < P.natDegree)
    (tame : ¬ ringChar k ∣ P.natDegree) :
    IsDomain (Cover k (algebraMap K[X] (Localization.Away D) P)) := by
  let : IsDomain (Localization.Away D) := Localization.Away.isDomain nz
  obtain ⟨i,inj,comp⟩ := CurveInterpolation.curve_away_fraction_embedding (F := RatFunc K) D nz
  exact polynomialPhase_coverDomain_of_embedding i inj _ P (DFunLike.congr_fun comp P) pos tame

end DimensionGrowth
