/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CurveSystems.Ramification.FourierCurveLowerConductor
import all DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierPuncturedCharacterEuler

/-! Changes in compact ranks and in absolute Swan conductors under restriction of the coefficient field. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module MeasureTheory
open scoped Classical ENNReal
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier EtaleLinearHom EtaleCompactSections ArtinSchreierTwist ArtinSchreierInfinity
open Stacks.EtaleCohomology Stacks.GroupCohomology
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
section Scalars
variable (R : Type) {S : Type} [Field R] [Field S] [Algebra R S]
    {G V : Type} [Group G] [AddCommGroup V] [Module R V] [Module S V] [IsScalarTower R S V]

/-- Regard a representation over the larger coefficient field as one over the smaller field. -/
@[expose] def residualRestrictScalars (ρ : Representation S G V) : Representation R G V where
  toFun g := (ρ g).restrictScalars R
  map_one' := by ext x; change ρ 1 x = x; rw [map_one]; rfl
  map_mul' g h := by ext x; change ρ (g*h) x = ρ g (ρ h x); rw [map_mul]; rfl

/-- Restriction multiplies every inertia fixed-space codimension by the field degree. -/
theorem inertiaFixedCodim_restrictScalars (ρ : Representation S G V) (I : Subgroup G) :
    inertiaFixedCodim (residualRestrictScalars R ρ) I = finrank R S * inertiaFixedCodim ρ I := by
  let W := Representation.invariants (ρ.comp I.subtype)
  have fixed : Representation.invariants ((residualRestrictScalars R ρ).comp I.subtype) = W.restrictScalars R := by rfl
  rw [inertiaFixedCodim,fixed,inertiaFixedCodim,← Module.finrank_mul_finrank R S V]
  change _ - finrank R W = _ * (_ - finrank S W)
  rw [← Module.finrank_mul_finrank R S W,Nat.mul_sub]

variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
/-- The absolute Swan conductor scales by the same field degree at every geometric place. -/
theorem coefficientSwan_restrictScalars (O : ValuationSubring Ω) (ρ : Representation S (Gal(Ω/F)) V) :
    coefficientSwan O (residualRestrictScalars R ρ) = (finrank R S : ℝ≥0∞) * coefficientSwan O ρ := by
  rw [coefficientSwan,coefficientSwan,← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  apply lintegral_congr
  intro t
  by_cases h : t ∈ Set.Ioi (0:ℝ)
  · simp only [Set.indicator_of_mem h,inertiaFixedCodim_restrictScalars,Nat.cast_mul]
  · simp only [Set.indicator_of_notMem h,mul_zero]

/-- Every actual compact cohomology group scales in rank under finite restriction of scalars. -/
theorem compactFinrank_restrictScalars {X Y : Scheme.{0}} (u : X ⟶ Y) [IsOpenImmersion u]
    (T : Sheaf X.smallEtaleTopology (ModuleCat.{0} S)) (d : ℕ) :
    finrank R ((fourierCompactModuleFunctor u R d).obj ((restrictCoeff X (algebraMap R S)).obj T)) =
      finrank R S * finrank S ((fourierCompactModuleFunctor u S d).obj T) := by
  let W := (fourierCompactModuleFunctor u S d).obj T
  let := Module.restrictScalars R S W
  let := IsScalarTower.restrictScalars R S W
  exact (fourierCompactModule_restrictScalars u (algebraMap R S) T d).toLinearEquiv.finrank_eq.trans
    (Module.finrank_mul_finrank R S W).symm

end Scalars
section Characters
open KloostermanPolynomialCover
variable (R : Type) {S : Type} [Field R] [Field S] [Finite S] [CharP S 2] [Algebra R S]
    (K : Type) [Field K] [IsAlgClosed K] [NeZero (2 : K)] (T : Finset (Point K 2))
    (pole : kloostermanInfinity K ∈ T) (H : Type) [Field H] [Fintype H] [Algebra H K]
    (ψ : AddChar H S) {v : GenericPoint K} (hv : v ^ Fintype.card H - v =
      algebraMap (RatFunc K) (GenericPoint K) RatFunc.X)
local notation "j₀" => (coordinatePuncturedLine K T).ι
local notation "F₀" => (puncturedCoordinateCharacterSystem K T pole H ψ hv).F
local notation "r" d:arg => finrank R ((fourierCompactModuleFunctor (j₀) R d).obj
    ((restrictCoeff _ (algebraMap R S)).obj (F₀)))

/-- On the complement of T, the actual restricted character has first compact rank
`[S:R] * (#T - 1)`, compact rank zero in degree zero and in every degree at least two. -/
theorem puncturedRestrictedCharacter_compactRanks (odd : ringChar H ≠ 2) (nt : ψ ≠ 1) :
    (r 1) = finrank R S * (T.card - 1) ∧ (r 0) = 0 ∧ ∀ d, (r (d+2)) = 0 := by
  have rank (d : ℕ) : (r d) = finrank R S * puncturedCharacterRank K T pole H ψ d := by
    rw [compactFinrank_restrictScalars,puncturedCoordinateCharacterSystem_sheaf]; rfl
  obtain ⟨zero,high⟩ := puncturedCharacterRank_vanish K T pole H ψ odd nt
  simp only [rank,puncturedCharacterRank_first K T pole H ψ odd nt,zero,high,mul_zero,and_self,forall_const]

end Characters
end DimensionGrowth.Fourier
