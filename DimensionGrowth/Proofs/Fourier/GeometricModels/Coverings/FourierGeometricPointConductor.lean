/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierGeometricCoefficientEuler
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Ramification.FourierDominantTwistSwan

/-! Isolating one Swan conductor by twisting a geometric local system with
a character which has a single pole of higher conductor. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology Stacks.Frobenius Module
open scoped MatrixGroups ENNReal
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier ArtinSchreierInfinity ArtinSchreierTwist FixedSquareEllipticOpen
  EtaleCompactSections ParameterProjectiveLine
set_option quotPrecheck false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private def scalarMatrixTwist {G : Type*} [Group G] {S : Type} [Field S] {r : ℕ}
    (ρ : G →* GL (Fin r) S) (χ : G →* Sˣ) : G →* GL (Fin r) S where
  toFun g := Matrix.GeneralLinearGroup.scalar (Fin r) (χ g) * ρ g
  map_one' := by simp
  map_mul' g h := by
    simp only [map_mul,mul_assoc]
    rw [← mul_assoc (Matrix.GeneralLinearGroup.scalar (Fin r) (χ h)) (ρ g),
      Matrix.GeneralLinearGroup.scalar_commute (χ h) (ρ g),mul_assoc]

private theorem continuous_scalarMatrixTwist {G : Type*} [Group G] [TopologicalSpace G]
    {S : Type} [Field S] [TopologicalSpace S] [IsTopologicalRing S] {r : ℕ}
    (ρ : G →* GL (Fin r) S) (χ : G →* Sˣ) (cr : Continuous ρ) (cc : Continuous χ) :
    Continuous (scalarMatrixTwist ρ χ) := by
  have mat : Continuous (Matrix.scalar (Fin r) : S →+* Matrix (Fin r) (Fin r) S) := by
    apply continuous_matrix
    intro i j
    by_cases eq : i = j
    · simp only [Matrix.scalar_apply,Matrix.diagonal_apply,eq,ite_true]
      exact continuous_id
    · simpa [Matrix.scalar_apply,Matrix.diagonal_apply,eq] using (continuous_const : Continuous (fun _ : S ↦ (0:S)))
  exact (((Continuous.units_map _ mat).comp cc).mul cr)

private theorem scalarMatrixTwist_action {G H : Type*} [Group G] [Group H] {S : Type} [Field S] {r : ℕ}
    (ρ : G →* GL (Fin r) S) (χ : G →* Sˣ) (π : H →* G) (g : H) (v : Fin r → S) :
    matrixRepresentation ((scalarMatrixTwist ρ χ).comp π) g v =
      (χ (π g) : S) • matrixRepresentation (ρ.comp π) g v := by
  simp only [matrixRepresentation_apply,MonoidHom.comp_apply,scalarMatrixTwist,MonoidHom.coe_mk,
    OneHom.coe_mk,Units.val_mul,Matrix.GeneralLinearGroup.coe_scalar,← Matrix.mulVec_mulVec]
  ext i
  simp [Matrix.mulVec,Matrix.scalar_apply,Matrix.diagonal_apply,dotProduct]

variable {k : Type} [Field k] [Fintype k] (P : Finset (Point (Alg k) 2))
local notation "K" => Alg k
local notation "U" => (coordinatePuncturedLine (Alg k) P).toScheme
local notation "jU" => (coordinatePuncturedLine (Alg k) P).ι
local notation "π" => (curveModelGenericRestriction (K) (jU) (𝟙 (U))).toMonoidHom
local notation "G" => EtaleFundamentalGroup (U) ((curveGeometricGenericPoint (K) (jU)).map (𝟙 (U)))
local notation "F" => PadicAlgCl 2
/-- GOS for the actual algebraic-coefficient system makes the total of
its original real-valued Swan conductors an integer. -/
theorem geometricAlgebraic_totalSwan_integer
    (O : P → ValuationSubring (GenericPoint (Alg k)))
  (above : ∀ z : P, (O z).comap (algebraMap (RatFunc (Alg k)) (GenericPoint (Alg k))) =
    (parameterPlace z.val).valuationSubring)
  (p : ℕ) [Fact p.Prime] [CharP k p] (odd : p ≠ 2)
  {r : ℕ} (ρ : G →* GL (Fin r) (F)) (cr : Continuous ρ) :
    ∃ a : ℤ, (a:ℝ) = ∑ z : P, (coefficientSwan (O z) (matrixRepresentation (ρ.comp (π)))).toReal := by
  let B := BigEtaleSite.containing (U)
  let size := BigEtaleSite.contains_containing (U)
  let M := GeometricCoefficientModel.ofContinuous P ρ cr
  let h (i : ℤ) := finrank (F) (M.compactCohomology P B size ρ i)
  have gos := M.eulerPoincare P B size O above p odd ρ
  change (h 0:ℝ) - h 1 + h 2 = (r:ℝ)*(2-P.card) - _ at gos
  refine ⟨(r:ℤ)*(2-P.card) - ((h 0:ℤ)-h 1+h 2),?_⟩
  push_cast
  change (r:ℝ)*(2-P.card) - ((h 0:ℝ)-h 1+h 2) = _
  linarith

/-- At a marked point admitting a single-pole character of integral
conductor strictly larger than the Swan of the original stalk, that
original Swan is itself a natural number. -/
theorem geometricAlgebraic_swan_nat_of_dominant_character
    (O : P → ValuationSubring (GenericPoint (Alg k)))
  (above : ∀ z : P, (O z).comap (algebraMap (RatFunc (Alg k)) (GenericPoint (Alg k))) =
    (parameterPlace z.val).valuationSubring)
  (p : ℕ) [Fact p.Prime] [CharP k p] (odd : p ≠ 2)
  {r : ℕ} (ρ : G →* GL (Fin r) (F)) (cr : Continuous ρ) (x : P) (χ : G →* (F)ˣ)
    (cc : Continuous χ) (n : ℕ) (atPole : coefficientSwan (O x) (characterLine (χ.comp (π))) = n)
    (dominates : (coefficientSwan (O x) (matrixRepresentation (ρ.comp (π)))) < n)
    (away : ∀ z : P, z ≠ x → ∀ t : ℝ, 0 < t →
      upperAt (RatFunc (Alg k)) (O z) t ≤ (χ.comp (π)).ker) :
    ∃ h : ℕ, (coefficientSwan (O x) (matrixRepresentation (ρ.comp (π)))) = h := by
  classical
  let τ := scalarMatrixTwist ρ χ
  have ct : Continuous τ := continuous_scalarMatrixTwist ρ χ cr cc
  let action := scalarMatrixTwist_action ρ χ (π)
  obtain ⟨a,ha⟩ := geometricAlgebraic_totalSwan_integer P O above p odd ρ cr
  obtain ⟨b,hb⟩ := geometricAlgebraic_totalSwan_integer P O above p odd τ ct
  have pole := coefficientSwan_twist_of_swan_lt (O x) _ _ (χ.comp (π)) action (atPole ▸ dominates)
  have value : (coefficientSwan (O x) (matrixRepresentation (τ.comp (π)))) = ↑(r*n) := by
    rw [pole,atPole,Module.finrank_fin_fun,Nat.cast_mul]
  have other (z : P) (hz : z ≠ x) : (coefficientSwan (O z) (matrixRepresentation (τ.comp (π)))) = (coefficientSwan (O z) (matrixRepresentation (ρ.comp (π)))) :=
    coefficientSwan_twist_of_tameCharacter (O z) _ _ (χ.comp (π)) action (away z hz)
  have eq := Finset.sum_congr (s₁ := Finset.univ.erase x) rfl
    (fun z hz ↦ congrArg ENNReal.toReal (other z (Finset.mem_erase.mp hz).1))
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x)] at ha hb
  rw [eq,value,ENNReal.toReal_natCast] at hb
  let h := a-b+(r*n:ℕ)
  have recover : (h:ℝ) = (coefficientSwan (O x) (matrixRepresentation (ρ.comp (π)))).toReal := by
    simp only [h,Int.cast_add,Int.cast_sub,Int.cast_natCast,ha,hb]
    ring
  have nn : 0 ≤ h := by exact_mod_cast (recover.trans_ge ENNReal.toReal_nonneg)
  refine ⟨h.toNat,(ENNReal.toReal_eq_toReal_iff' (dominates.trans (ENNReal.natCast_lt_top n)).ne
    (ENNReal.natCast_ne_top h.toNat)).mp ?_⟩
  rw [ENNReal.toReal_natCast,← recover]
  exact_mod_cast (Int.toNat_of_nonneg nn).symm

end DimensionGrowth.Fourier
