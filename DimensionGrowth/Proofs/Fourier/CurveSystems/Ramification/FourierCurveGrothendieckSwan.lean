/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Cohomology.FourierCurveGrothendieckEuler
public import DimensionGrowth.Proofs.Fourier.CurveSystems.Ramification.FourierCurveTameConductor
import all DimensionGrowth.Proofs.Fourier.CurveSystems.Ramification.FourierCurveTameConductor
import all DimensionGrowth.Proofs.Fourier.CurveSystems.Ramification.FourierCurveLowerConductor

/-! The positive-ramification conductor defines an additive invariant of
the exact Grothendieck group on the original finite Galois quotient. -/
public noncomputable section
open CategoryTheory TauCeti
open scoped ENNReal WithZero IntermediateField MonoidAlgebra Classical
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier ArtinSchreierInfinity FixedSquareEllipticOpen
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {S F N : Type} [Field S] [CharP S 2] [Field F] [Field N] [Algebra F N]
    [FiniteDimensional F N] {p : ℕ} [hp : Fact p.Prime] [CharP N p] (odd : p ≠ 2)
    (w : Valuation N ℤᵐ⁰) (nw : Function.Surjective w)
local notation "G" => Gal(N/F)

include odd nw in
/-- On each positive lower group, invariants remain exact over the
original characteristic-two coefficient field in odd geometric characteristic. -/
theorem positiveLowerFixedCodim_exact {T : ShortComplex (FDRep S (G))} (h : T.ShortExact) (i : ℕ) :
    inertiaFixedCodim T.X₂.ρ (lowerGroup F w (i+1)) =
      inertiaFixedCodim T.X₁.ρ (lowerGroup F w (i+1)) + inertiaFixedCodim T.X₃.ρ (lowerGroup F w (i+1)) := by
  let I := lowerGroup F w (i+1)
  let := Fintype.ofFinite I
  have gp : IsPGroup p I := (lowerOne_isPGroup (F:=F) (p:=p) w nw).to_le (lowerGroup_antitone w (by omega : 1 ≤ i+1))
  obtain ⟨n,card⟩ := gp.exists_card_eq
  have nz : (p:S) ≠ 0 := mt ((CharP.cast_eq_zero_iff S 2 p).mp)
    (Nat.prime_two.coprime_iff_not_dvd.mp ((Nat.coprime_primes Nat.prime_two hp.out).2 odd.symm))
  have unit : IsUnit (Fintype.card I : S) := by
    rw [←Nat.card_eq_fintype_card,card,Nat.cast_pow]
    exact (isUnit_iff_ne_zero.mpr nz).pow _
  let := unit.invertible
  let Q : InertiaQuotient T.X₂.ρ I :=
    { H := I, π := MonoidHom.id _, onto := Function.surjective_id, action := T.X₂.ρ.comp I.subtype, factors := fun _ ↦ rfl }
  obtain ⟨f,g,ef,eg,inj,ex,onto⟩ := residualSequence_maps h
  exact inertiaFixedCodim_exact_of_unitQuotient _ _ _ f g ef eg inj ex onto I Q

include odd nw in
theorem quotientSwan_shortExact {T : ShortComplex (FDRep S (G))} (h : T.ShortExact) :
    (quotientUpperSwan F w T.X₂.ρ).toReal =
      (quotientUpperSwan F w T.X₁.ρ).toReal + (quotientUpperSwan F w T.X₃.ρ).toReal := by
  rw [←ENNReal.toReal_add (quotientUpperSwan_lt_top w nw T.X₁.ρ).ne (quotientUpperSwan_lt_top w nw T.X₃.ρ).ne]
  apply congrArg ENNReal.toReal
  obtain ⟨m,stop⟩ := exists_lowerConductorCutoff (F:=F) w nw
  simp only [quotientUpperSwan_eq_lowerConductorSum w _ m stop,lowerConductorSum, positiveLowerFixedCodim_exact odd w nw h,
    Nat.cast_add,add_mul,Finset.sum_add_distrib]

include p hp odd nw in
/-- The actual local Swan integral as a homomorphism on the group-algebra
Grothendieck group. -/
def quotientSwanK0 : ExactK0 (finiteModulesExactStructure S[(G)]) →+ ℝ :=
  liftFDRepK0 (fun A : FDRep S (G) ↦ (quotientUpperSwan F w A.ρ).toReal)
    (fun _ h ↦ quotientSwan_shortExact odd w nw h)

theorem quotientSwanK0_of (A : FDRep S (G)) :
    letI : Module.Finite S[(G)] (Representation.asModule A.ρ) := Module.Finite.of_restrictScalars_finite S S[(G)] _
    quotientSwanK0 odd w nw (ExactK0.of (FGModuleCat.of S[(G)] (Representation.asModule A.ρ))) =
      (quotientUpperSwan F w A.ρ).toReal := by
  let := Module.Finite.of_restrictScalars_finite S S[(G)] (Representation.asModule A.ρ)
  apply liftFDRepK0_of
end DimensionGrowth.Fourier
