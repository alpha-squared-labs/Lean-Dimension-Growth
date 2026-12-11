/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricCoefficientEuler
import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricPointConductor
import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricCharacterLift
import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierMarkedSinglePoleCharacter
public import Mathlib.Logic.Small.Basic
import all DimensionGrowth.Proofs.Fourier.CurveSystems.Monodromy.FourierCurveModelFromMonodromy
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.LocalConnectedness.FinitePointKernel

/-! The curve fields of the étale signature, evaluated on all continuous
algebraic two-adic matrix representations of the geometric marked curve. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.Frobenius Module
open scoped MatrixGroups ENNReal
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier ArtinSchreierInfinity FixedSquareEllipticOpen EtaleCompactSections ParameterProjectiveLine
set_option quotPrecheck false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 300000

variable {k : Type} [Field k] [Fintype k] (P : Finset (Point (Alg k) 2))
local notation "K" => Alg k
local notation "curveU" => (coordinatePuncturedLine (Alg k) P).toScheme
local notation "jU" => (coordinatePuncturedLine (Alg k) P).ι
local notation "π" => (curveModelGenericRestriction (K) (jU) (𝟙 (curveU))).toMonoidHom
local notation "G" => EtaleFundamentalGroup (curveU) ((curveGeometricGenericPoint (K) (jU)).map (𝟙 (curveU)))
local notation "F" => PadicAlgCl 2
local notation "B" => BigEtaleSite.containing (curveU)
local notation "size" => BigEtaleSite.contains_containing (curveU)

/-- All continuous representations in the given coordinates and rank. -/
abbrev GeometricCurveRepresentation (r : ℕ) := {ρ : G →* GL (Fin r) (F) // Continuous ρ}

/-- Generic monodromy is surjective, so restriction embeds the large type of
representations into homomorphisms out of the small absolute Galois group. -/
instance geometricCurveRepresentationSmall (r : ℕ) : Small.{0} (GeometricCurveRepresentation P r) := by
  have onto : Function.Surjective (π) :=
    (surjective_etaleFundamentalGroupMap_of_isIso (𝟙 (curveU)) _).comp (curveGenericMonodromy_surjective (K) (jU))
  apply small_of_injective (f := fun ρ : GeometricCurveRepresentation P r ↦ ρ.val.comp (π))
  intro a b eq
  apply Subtype.ext
  apply MonoidHom.ext
  intro g
  obtain ⟨v,rfl⟩ := onto g
  exact DFunLike.congr_fun eq v

/-- A small realization of all finite ranks with their geometric monodromy. -/
abbrev GeometricCurveSystem := Σ r : ℕ, Shrink.{0} (GeometricCurveRepresentation P r)

/-- The small realization contains every original coordinate representation. -/
def GeometricCurveSystem.ofRepresentation {r : ℕ} (ρ : G →* GL (Fin r) (F))
    (hρ : Continuous ρ) : GeometricCurveSystem P :=
  ⟨r,equivShrink _ ⟨ρ,hρ⟩⟩

/-- Recover the continuous monodromy of a system. -/
def GeometricCurveSystem.representation (L : GeometricCurveSystem P) : GeometricCurveRepresentation P L.1 :=
  (equivShrink _).symm L.2

omit [Fintype k] in
@[simp] theorem geometricCurveSystem_representation_ofRepresentation
    {r : ℕ} (ρ : G →* GL (Fin r) (F)) (hρ : Continuous ρ) :
    (GeometricCurveSystem.ofRepresentation P ρ hρ).representation P = ⟨ρ,hρ⟩ := by
  exact (equivShrink _).symm_apply_apply _

omit [Fintype k] in
@[simp] theorem geometricCurveSystem_ofRepresentation_representation (L : GeometricCurveSystem P) :
    GeometricCurveSystem.ofRepresentation P (L.representation P).val (L.representation P).property = L := by
  obtain ⟨r,c⟩ := L
  exact congrArg (fun v ↦ (⟨r,v⟩ : GeometricCurveSystem P)) ((equivShrink _).apply_symm_apply c)

/-- The group in each degree is evaluated on a finite coefficient model
of the original algebraic monodromy and extended to algebraic coefficients. -/
def GeometricCurveRepresentation.compactRank {r : ℕ} (σ : GeometricCurveRepresentation P r) (i : ℕ) : ℕ :=
  let M := GeometricCoefficientModel.ofContinuous P σ.val σ.property
  finrank (F) (M.compactCohomology P (B) (size) σ.val i)

/-- The original upper-numbering conductor at the indicated prolongation. -/
def GeometricCurveRepresentation.localSwan {r : ℕ} (σ : GeometricCurveRepresentation P r) (z : P) : ℝ≥0∞ :=
  coefficientSwan (extendedParameterPlace z.val) (matrixRepresentation (σ.val.comp (π)))

/-- The conductor in the original coordinates of a small curve system. -/
abbrev GeometricCurveSystem.localSwan (L : GeometricCurveSystem P) (z : P) : ℝ≥0∞ :=
  GeometricCurveRepresentation.localSwan P (L.representation P) z

/-- Replace the four curve fields of a seed by the geometric marked-curve
realization, including its compact groups and the integer part of each conductor. -/
def _root_.DimensionGrowth.EtaleData.withGeometricCurveSystems (seed : EtaleData) : EtaleData := { seed with
  curveSystem := fun _ _ _ P ↦ GeometricCurveSystem P
  curveRank := fun L ↦ L.1
  curveCompactRank := fun {_} _ _ {P} L i ↦ GeometricCurveRepresentation.compactRank P (GeometricCurveSystem.representation P L) i
  swan := fun {_} _ _ {P} L z ↦ ⌊(GeometricCurveSystem.localSwan P L z).toReal⌋₊ }

variable (seed : EtaleData) {r : ℕ}
local notation "realized" => seed.withGeometricCurveSystems

@[simp] theorem curveRank_of_geometricRepresentation (ρ : G →* GL (Fin r) (F)) (hρ : Continuous ρ) : (realized).curveRank (k:=k) (U:=P) (GeometricCurveSystem.ofRepresentation P ρ hρ) = r := rfl

theorem curveCompactRank_of_geometricRepresentation (ρ : G →* GL (Fin r) (F)) (hρ : Continuous ρ) (i : ℕ) :
    (realized).curveCompactRank (k:=k) (U:=P) (GeometricCurveSystem.ofRepresentation P ρ hρ) i = finrank (F)
      ((GeometricCoefficientModel.ofContinuous P ρ hρ).compactCohomology P (B) (size) ρ i) := by
  change GeometricCurveRepresentation.compactRank P _ i =
    GeometricCurveRepresentation.compactRank P (⟨ρ,hρ⟩ : GeometricCurveRepresentation P r) i
  rw [geometricCurveSystem_representation_ofRepresentation P ρ hρ]

theorem swan_of_geometricRepresentation (ρ : G →* GL (Fin r) (F)) (hρ : Continuous ρ) (z : P) :
    (realized).swan (k:=k) (U:=P) (GeometricCurveSystem.ofRepresentation P ρ hρ) z =
      ⌊(coefficientSwan (extendedParameterPlace z.val)
        (matrixRepresentation (ρ.comp (π)))).toReal⌋₊ := by
  change ⌊(GeometricCurveRepresentation.localSwan P _ z).toReal⌋₊ =
    ⌊(GeometricCurveRepresentation.localSwan P (⟨ρ,hρ⟩ : GeometricCurveRepresentation P r) z).toReal⌋₊
  rw [geometricCurveSystem_representation_ofRepresentation P ρ hρ]

/-- GOS for this realization as soon as each of its original upper-numbering
conductors is integral. No integrality assumption is part of the object type. -/
theorem geometricCurveFormula_of_integralSwans (L : GeometricCurveSystem P)
    (odd : ringChar k ≠ 2) (natSwan : ∀ z : P, ∃ n : ℕ, L.localSwan P z = n) :
    CurveFormula (k:=k) (P:=P) (realized) L := by
  have : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
  let σ := L.representation P
  let M := GeometricCoefficientModel.ofContinuous P σ.val σ.property
  have cond (z : P) : ((realized).swan (k:=k) (U:=P) L z : ℝ≥0∞) = L.localSwan P z := by
    obtain ⟨n,hn⟩ := natSwan z
    change (⌊(L.localSwan P z).toReal⌋₊ : ℝ≥0∞) = L.localSwan P z
    simp [hn]
  exact (M.markedResidualComparison P (B) (size) (fun z ↦ extendedParameterPlace z.val)
    (fun z ↦ extendedParameterPlace_over z.val) (ringChar k) odd σ.val (realized) L rfl cond rfl).some.curveFormula odd

/-- The fourth Fourier input for the entire realized curve field follows
from integrality of the Swan integral of every original representation. -/
theorem geometricCurveFormulas_of_integralRepresentations (odd : ringChar k ≠ 2)
    (integral : ∀ (r : ℕ) (σ : GeometricCurveRepresentation P r) (z : P),
      ∃ n : ℕ, coefficientSwan (extendedParameterPlace z.val)
        (matrixRepresentation (σ.val.comp (π))) = n) :
    ∀ L : (realized).curveSystem k P, CurveFormula (k:=k) (P:=P) (realized) L := by
  intro L
  exact geometricCurveFormula_of_integralSwans P seed L odd (integral L.1
    (GeometricCurveSystem.representation P L))

private theorem exists_dominatingGeometricCharacter (odd : ringChar k ≠ 2) {r : ℕ}
    (σ : GeometricCurveRepresentation P r) (x : P) :
    ∃ (ψ : G →* (F)ˣ), Continuous ψ ∧ ∃ m : ℕ,
      coefficientSwan (extendedParameterPlace x.val) (characterLine (ψ.comp (π))) = m ∧
      GeometricCurveRepresentation.localSwan P σ x < m ∧
      ∀ (y : P), y ≠ x → ∀ t : ℝ, 0 < t →
        upperAt (RatFunc (K)) (extendedParameterPlace y.val) t ≤ (ψ.comp (π)).ker := by
  classical
  let p := ringChar k
  have hp : p.Prime := CharP.char_is_prime k _
  have : Fact p.Prime := ⟨hp⟩
  let : Algebra (ZMod p) k := ZMod.algebra _ _
  let O (z : P) := extendedParameterPlace z.val
  have above (z : P) := extendedParameterPlace_over z.val
  let M := GeometricCoefficientModel.ofContinuous P σ.val σ.property
  let sw := GeometricCurveRepresentation.localSwan P σ x
  have fin : sw < ⊤ := M.swan_lt_top P O above p odd σ.val x
  obtain ⟨a,ha⟩ := exists_nat_gt sw.toReal
  let m := p * a + 1
  have pos : 0 < m := by dsimp [m]; omega
  have cop : p.Coprime m := (Nat.coprime_mul_left_add_right p 1 a).mpr (Nat.coprime_one_right _)
  have dom : sw < m := by
    apply (ENNReal.toReal_lt_toReal fin.ne (ENNReal.natCast_ne_top m)).mp
    rw [ENNReal.toReal_natCast]
    apply ha.trans_le
    exact_mod_cast (Nat.le_trans (Nat.le_mul_of_pos_left a hp.pos) (Nat.le_succ _))
  obtain ⟨T,fT,finT,chT,aT,poles⟩ :=
    exists_markedSinglePoleCharacter_extension (p:=p) P O above (ZMod 2) odd
  obtain ⟨χ,⟨localSystem⟩,pole,rest⟩ := poles x m pos cop
  obtain ⟨ι,ψ,_,cont,_,ker⟩ := exists_geometricCharacterLift (K) T (jU) χ localSystem
  refine ⟨ψ,cont,m,(characterLine_swan_of_ker_eq _ χ ker (O x)).trans pole,dom,?_⟩
  intro y hy t ht
  rw [ker]
  have inertia := rest y hy
  rw [← upperAt_zero_eq_inertia] at inertia
  exact (iInf_mono fun _ ↦ Subgroup.comap_mono (Subgroup.map_mono
    (TauCeti.IsLocalRing.upperRamificationGroup_antitone _ _ ht.le))).trans inertia

/-- Each marked conductor of the original continuous representation is a natural
number. A character on the same punctured curve isolates the chosen place. -/
theorem geometricCurveRepresentation_swan_nat (odd : ringChar k ≠ 2) {r : ℕ}
    (σ : GeometricCurveRepresentation P r) (x : P) :
    ∃ n : ℕ, GeometricCurveRepresentation.localSwan P σ x = n := by
  have : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
  obtain ⟨ψ,cont,m,pole,dom,away⟩ := exists_dominatingGeometricCharacter P odd σ x
  exact geometricAlgebraic_swan_nat_of_dominant_character P (fun y ↦ extendedParameterPlace y.val)
    (fun y ↦ extendedParameterPlace_over y.val) (ringChar k) odd σ.val σ.property x ψ cont m pole dom away

/-- The natural-number field of the signature equals the full upper-numbering
Swan integral at every marked point in odd characteristic. -/
theorem geometricCurveSignature_swan_eq (odd : ringChar k ≠ 2) (L : (realized).curveSystem k P) (x : P) :
    ((realized).swan (k:=k) (U:=P) L x : ℝ≥0∞) = GeometricCurveSystem.localSwan P L x := by
  obtain ⟨n,hn⟩ := geometricCurveRepresentation_swan_nat P odd (GeometricCurveSystem.representation P L) x
  change (⌊(GeometricCurveRepresentation.localSwan P (GeometricCurveSystem.representation P L) x).toReal⌋₊ : ℝ≥0∞) =
    GeometricCurveRepresentation.localSwan P (GeometricCurveSystem.representation P L) x
  simp [hn]

/-- A change of the noncurve fields of the ambient étale data preserves the
geometric residual comparison whenever its three numerical curve fields agree
with the realized system. -/
theorem markedResidualComparison_of_geometricCurveFields (target : EtaleData)
    (L : target.curveSystem k P) (geo : GeometricCurveSystem P) (odd : ringChar k ≠ 2)
    (rank : target.curveRank L = geo.1)
    (compact : ∀ i : ℕ, target.curveCompactRank L i =
      GeometricCurveRepresentation.compactRank P (geo.representation P) i)
    (swan : ∀ z : P, target.swan L z = ⌊(geo.localSwan P z).toReal⌋₊) :
    Nonempty (MarkedResidualComparison (k:=k) (P:=P) (E:=target) L) := by
  let σ := geo.representation P
  let M := GeometricCoefficientModel.ofContinuous P σ.val σ.property
  have : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k _⟩
  apply M.markedResidualComparison P (B) (size) (fun z ↦ extendedParameterPlace z.val)
    (fun z ↦ extendedParameterPlace_over z.val) (ringChar k) odd σ.val target L rank
  · intro z
    obtain ⟨n,hn⟩ := geometricCurveRepresentation_swan_nat P odd σ z
    rw [swan z]
    change (⌊(GeometricCurveRepresentation.localSwan P σ z).toReal⌋₊ : ℝ≥0∞) =
      GeometricCurveRepresentation.localSwan P σ z
    simp [hn]
  · rw [compact 0,compact 1,compact 2]
    rfl

/-- The genuine residual system, including the comparison of Euler
characteristics with the geometric algebraic-coefficient compact groups. -/
theorem geometricCurveSignature_markedResidualComparison (L : (realized).curveSystem k P)
    (odd : ringChar k ≠ 2) :
    Nonempty (MarkedResidualComparison (k:=k) (P:=P) (E:=(realized)) L) :=
  markedResidualComparison_of_geometricCurveFields P (realized) L L odd rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- On every odd-characteristic marked projective line, all genuine systems of
the realized signature satisfy the integer Euler–Poincaré formula. -/
theorem geometricCurveSignature_curveFormula (L : (realized).curveSystem k P) (odd : ringChar k ≠ 2) :
    CurveFormula (k:=k) (P:=P) (realized) L :=
  geometricCurveFormulas_of_integralRepresentations P seed odd
    (fun _ σ x ↦ geometricCurveRepresentation_swan_nat P odd σ x) L

end DimensionGrowth.Fourier
