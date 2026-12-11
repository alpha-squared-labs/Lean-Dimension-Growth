/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricResidualEuler
public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierOrdinaryAssembly
import all DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveReduction

/-! The common realization can be tested on its marked geometric curve.
Restriction of scalars permits a positive multiplicity, and integral
specialization only needs to preserve the Euler characteristic. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module
open scoped ENNReal TensorProduct
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier FixedSquareEllipticOpen
variable {E : EtaleData} {k : Type} [Field k] [Fintype k] {P : Finset (Point (Alg k) 2)}
variable (L : E.curveSystem k P)

structure MarkedResidualComparison where
  S : Type
  [field : Field S]
  [finite : Finite S]
  [residue : CharP S 2]
  V : Type
  [group : AddCommGroup V]
  [space : Module S V]
  [finiteDimensional : FiniteDimensional S V]
  ρ : Representation S (GeometricGroup (Alg k)) V
  system : GenericCurveLocalSystem (Alg k) (coordinatePuncturedLine (Alg k) P).ι ρ
  places : P → ValuationSubring (GenericPoint (Alg k))
  above : ∀ x, (places x).comap (algebraMap (RatFunc (Alg k)) (GenericPoint (Alg k))) =
    (parameterPlace x.val).valuationSubring
  degree : ℕ
  positive : 0 < degree
  rank : finrank S V = degree * E.curveRank L
  swan : ∀ x, coefficientSwan (places x) ρ = ↑(degree * E.swan L x)
  compact : system.compactEuler = (degree : ℤ) *
    ((E.curveCompactRank L 0 : ℤ) - E.curveCompactRank L 1 + E.curveCompactRank L 2)

attribute [local instance] MarkedResidualComparison.field MarkedResidualComparison.finite
  MarkedResidualComparison.residue MarkedResidualComparison.group MarkedResidualComparison.space
  MarkedResidualComparison.finiteDimensional
  CurveReduction.ring CurveReduction.localRing CurveReduction.coefficients CurveReduction.residueFinite
  CurveReduction.residueCharacteristic CurveReduction.additive CurveReduction.moduleSpace CurveReduction.free
  CurveReduction.finite

variable {L}
/-- In restriction of scalars, the rank, conductors and compact Euler
characteristic have the same multiplicity. Compose that comparison with
the one on the geometric residue sheaf. -/
def MarkedResidualComparison.ofMultiple {E' : EtaleData} {L' : E'.curveSystem k P}
    (M : MarkedResidualComparison L') (L : E.curveSystem k P) {d : ℕ} (hd : 0 < d)
    (rank : E'.curveRank L' = d * E.curveRank L)
    (swan : ∀ x : P, E'.swan L' x = d * E.swan L x)
    (compact : (E'.curveCompactRank L' 0 : ℤ) - E'.curveCompactRank L' 1 + E'.curveCompactRank L' 2 =
      (d : ℤ) * ((E.curveCompactRank L 0 : ℤ) - E.curveCompactRank L 1 + E.curveCompactRank L 2)) :
    MarkedResidualComparison L where
  S := M.S
  V := M.V
  ρ := M.ρ
  system := M.system
  places := M.places
  above := M.above
  degree := M.degree * d
  positive := Nat.mul_pos M.positive hd
  rank := by rw [M.rank,rank,mul_assoc]
  swan x := by rw [M.swan,swan,mul_assoc]
  compact := by rw [M.compact,compact,Nat.cast_mul,mul_assoc]

/-- A descended integral model supplies the test with multiplicity one,
even when reduction changes the dimensions of individual compact groups. -/
def DescendedCurveCohomology.markedResidualComparison {Q : CurveReduction E L} (D : DescendedCurveCohomology Q) :
    MarkedResidualComparison L where
  S := IsLocalRing.ResidueField Q.R
  V := (IsLocalRing.ResidueField Q.R) ⊗[Q.R] Q.V
  ρ := extendLattice _ Q.ρ
  system := Q.descendedSystem D.u D.unramified D.continuous
  places := Q.O
  above := D.above
  degree := 1
  positive := Nat.one_pos
  rank := by rw [one_mul,Module.finrank_baseChange,Q.rank]
  swan x := by
    rw [one_mul,Q.conductors]
    exact (upperSwan_reduction (Q.O x) Q.ρ (IsLocalRing.ResidueField Q.R) (Q.wild x)).symm
  compact := by
    rw [Nat.cast_one,one_mul,← D.compactEuler,← compactEuler_reduction (algebraMap Q.R Coeff)
      (IsLocalRing.residue Q.R) Q.C Q.termFree Q.termFinite Q.bounded]
    exact euler_three _ _ Q.compact

theorem MarkedResidualComparison.curveFormula (M : MarkedResidualComparison L) (odd : ringChar k ≠ 2) :
    CurveFormula E L :=
  curveFormula_of_geometricResidualComparison P M.places M.above E L M.ρ M.system
    M.positive odd M.rank M.swan M.compact

universe v u
attribute [local instance] NormalizedHeartComparison.category NormalizedHeartComparison.preadditive
  NormalizedHeartComparison.zero NormalizedHeartComparison.shift NormalizedHeartComparison.additiveShift
  NormalizedHeartComparison.triangulated NormalizedHeartComparison.commShift
  NormalizedHeartComparison.triangulatedFunctor NormalizedHeartComparison.exactFunctor

/-- The three remaining parts of FOURIER can be provided independently on
the same realization. Its curve input permits finite coefficient descent. -/
theorem perverseFourierInput_of_markedResidualComparisons (base : EtaleData) (ι : Coeff →+* ℂ)
    (dense : GenericLisseModels (base.withGeometricRanks ι))
    (heart : ∀ (k : Type) [Field k] [Fintype k] (m : ℕ) (ψ : AddChar k ℂ),
      ringChar k ≠ 2 → ψ ≠ 1 → Nonempty (NormalizedHeartComparison.{v,u} (base.withGeometricRanks ι) k m ψ))
    (curves : ∀ (k : Type) [Field k] [Fintype k] (P : Finset (Point (Alg k) 2))
      (L : (base.withGeometricRanks ι).curveSystem k P), ringChar k ≠ 2 → Nonempty (MarkedResidualComparison L)) :
    Claim.perverseFourierInput (base.withGeometricRanks ι) := by
  let E := base.withGeometricRanks ι
  refine ⟨uniformStrata_of_generic E (genericLissePieces_of_models E dense),?_,?_,
    fun k _ _ P L odd ↦ (curves k P L odd).some.curveFormula odd⟩
  · intro k _ _ p n m T ψ odd ⟨b,size⟩ fib nt z e i dim
    exact T.weightedDomain_rankCodimension size z base ι ψ odd nt fib e i dim
  · intro k _ _ m ψ L odd nt
    obtain ⟨N⟩ := heart k m ψ odd nt
    exact preservesPerverse E ψ N.t N.transform N.realize N.heart N.simple N.comparison L

end DimensionGrowth.Fourier
