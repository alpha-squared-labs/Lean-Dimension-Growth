/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Cohomology.FourierRamificationRestriction
import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierCoordinateResidue
import TauCeti.RingTheory.Valuation.Galois
import TauCeti.RingTheory.Valuation.RamificationGroup

/-! Absolute conductors of polynomial Artin–Schreier characters at the
pole and at every regular place of the geometric line. -/

public noncomputable section
open Polynomial
open scoped WithZero Pointwise
namespace DimensionGrowth.Fourier
open EllipticArtinSchreier ArtinSchreierInfinity KloostermanPolynomialCover

/-- Upper index zero recovers residue inertia even in an infinite normal extension. -/
theorem upperAt_zero_eq_inertia {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] [Normal F Ω]
    (O : ValuationSubring Ω) : upperAt F O 0 =
      (O.inertiaSubgroup F).map (O.decompositionSubgroup F).subtype := by
  rw [ValuationSubring.map_inertiaSubgroup_eq_iInf_comap_restrictNormalHom]
  unfold upperAt
  refine iInf_congr fun D ↦ ?_
  let P := O.comap (algebraMap D Ω)
  have zero : TauCeti.IsLocalRing.upperRamificationGroup (P.decompositionSubgroup F) P 0 =
      P.inertiaSubgroup F := by
    rw [TauCeti.IsLocalRing.upperRamificationGroup_zero,
      TauCeti.IsLocalRing.ramificationGroup_zero_eq_inertiaSubgroup]
  exact congrArg (fun H : Subgroup (P.decompositionSubgroup F) ↦
    (H.map (P.decompositionSubgroup F).subtype).comap (AlgEquiv.restrictNormalHom D)) zero

/-- An unramified character has absolute Swan conductor zero at the chosen place. -/
theorem characterSwan_zero_of_unramified {F Ω S : Type} [Field F] [Field Ω] [Algebra F Ω]
    [Normal F Ω] [Field S] (O : ValuationSubring Ω) (χ : Gal(Ω/F) →* Sˣ)
    (unramified : (O.inertiaSubgroup F).map (O.decompositionSubgroup F).subtype ≤ χ.ker) :
    coefficientSwan O (characterLine χ) = 0 := by
  classical
  have trivial (u : ℝ) (hu : 0 < u) : upperAt F O u ≤ χ.ker := by
    rw [← upperAt_zero_eq_inertia] at unramified
    apply le_trans _ unramified
    exact iInf_mono fun _ ↦ Subgroup.comap_mono (Subgroup.map_mono
      (TauCeti.IsLocalRing.upperRamificationGroup_antitone _ _ hu.le))
  unfold coefficientSwan
  rw [← MeasureTheory.lintegral_zero (μ := MeasureTheory.volume) (α := ℝ)]
  apply MeasureTheory.lintegral_congr
  intro u
  by_cases hu : 0 < u <;> simp [Set.mem_Ioi, hu, characterLine_fixedCodim, trivial]

/-- At a finite place a polynomial Artin–Schreier character is unramified,
independently of its degree and of the chosen prolongation. -/
theorem polynomialCharacter_finiteInertia {S k K : Type} [Field S] [Field k]
    [Fintype k] [Field K] [Algebra k K] (ψ : AddChar k S) (P : Polynomial K)
    {z : GenericPoint K}
    (root : z ^ Fintype.card k - z = algebraMap (RatFunc K) (GenericPoint K) (value P))
    (v : Valuation (RatFunc K) ℤᵐ⁰) [v.IsTrivialOn K] (finite : ¬ v.IsEquiv (infinity K))
    (O : ValuationSubring (GenericPoint K))
    (above : O.comap (algebraMap (RatFunc K) (GenericPoint K)) = v.valuationSubring) :
    (O.inertiaSubgroup (RatFunc K)).map (O.decompositionSubgroup (RatFunc K)).subtype ≤
      (ArtinSchreierTwist.character ψ root).ker := by
  have eqv : (O.valuation.comap (algebraMap (RatFunc K) (GenericPoint K))).IsEquiv v := by
    apply Valuation.isEquiv_iff_val_le_one.mpr
    intro a
    change O.valuation (algebraMap (RatFunc K) (GenericPoint K) a) ≤ 1 ↔ _
    rw [O.valuation_le_one_iff]
    exact SetLike.ext_iff.mp above a
  have h := ArtinSchreierTwist.polynomial_finite_inertia ψ P root v finite O.valuation eqv
  rw [O.valuationSubring_valuation] at h
  exact h

/-- The absolute Swan conductor vanishes at every finite regular place. -/
theorem polynomialCharacterSwan_eq_zero_at_finite {S k K : Type} [Field S] [Field k]
    [Fintype k] [Field K] [Algebra k K] (ψ : AddChar k S) (P : Polynomial K)
    {z : GenericPoint K}
    (root : z ^ Fintype.card k - z = algebraMap (RatFunc K) (GenericPoint K) (value P))
    (v : Valuation (RatFunc K) ℤᵐ⁰) [v.IsTrivialOn K] (finite : ¬ v.IsEquiv (infinity K))
    (O : ValuationSubring (GenericPoint K))
    (above : O.comap (algebraMap (RatFunc K) (GenericPoint K)) = v.valuationSubring) :
    coefficientSwan O (characterLine (ArtinSchreierTwist.character ψ root)) = 0 :=
  characterSwan_zero_of_unramified O _ (polynomialCharacter_finiteInertia ψ P root v finite O above)

theorem polynomialCharacterSwan_eq_degree {S k K : Type} [Field S] [Field k] [Fintype k]
    [Field K] [IsAlgClosed K] [Algebra k K]
    {p : ℕ} [hpp : Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]
    (ψ : AddChar k S) (nt : ψ ≠ 1) (P : Polynomial K) (pos : 0 < P.natDegree)
    (cop : p.Coprime P.natDegree) {z : GenericPoint K}
    (root : z ^ Fintype.card k - z = algebraMap (RatFunc K) (GenericPoint K) (value P))
    (O : ValuationSubring (GenericPoint K))
    (atPole : O.comap (algebraMap (RatFunc K) (GenericPoint K)) = (infinity K).valuationSubring) :
    coefficientSwan O (characterLine (ArtinSchreierTwist.character ψ root)) = P.natDegree := by
  let F := RatFunc K
  let Ω := GenericPoint K
  obtain ⟨L,normal,χ,nχ,_,factor,degree,w,_,above,_,groups,_⟩ :=
    polynomial_character_pole (p := p) ψ nt P pos cop root
  let : Normal F L := normal
  let : FiniteDimensional F L := Module.finite_of_finrank_pos (degree.symm ▸ hpp.out.pos)
  let : IsGalois F L := {}
  let D : FiniteGaloisIntermediateField F Ω := ⟨L⟩
  have full : w.valuationSubring.decompositionSubgroup F = ⊤ := by
    have atZero : upperGroup F w 0 = ⊤ := by simpa using groups 0
    rw [← top_le_iff, ← atZero]
    exact Subgroup.map_subtype_le _
  have baseEq : w.valuationSubring.comap (algebraMap F L) =
      (O.comap (algebraMap L Ω)).comap (algebraMap F L) := by
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq, atPole]
    exact (Valuation.isEquiv_iff_valuationSubring ..).mp above
  obtain ⟨g,hg⟩ := ValuationSubring.exists_algEquiv_smul_eq_of_comap_eq baseEq
  have fixed : g ∈ w.valuationSubring.decompositionSubgroup F := full ▸ Subgroup.mem_top _
  have place : O.comap (algebraMap L Ω) = w.valuationSubring := hg.symm.trans fixed
  have : IsAlgClosed (IsLocalRing.ResidueField (infinity K).valuationSubring) := by
    have h := coordinatePlaceResidue_closed (kloostermanInfinity K)
    rwa [FixedSquareEllipticOpen.parameterPlace_atInfinity] at h
  rw [factor]
  have eq := coefficientSwan_eq_of_finiteHerbrand O D w place
    (fun t _ {_ _} le ↦ finiteRestriction_map_upper O (infinity K) infinity_surjective atPole t le)
    _ (characterLine χ) (Representation.Equiv.refl _)
  exact eq.trans (quotientUpperSwan_singleBreak w χ nχ P.natDegree groups)

open FixedSquareEllipticOpen
/-- The sum of the absolute Swan conductors over any finite set of deleted
coordinates containing infinity. Finite places, including repeated zeros
of the polynomial, contribute zero. -/
theorem polynomialCharacterSwan_sum {S k K : Type} [Field S] [Field k] [Fintype k]
    [Field K] [IsAlgClosed K] [Algebra k K]
    {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]
    (ψ : AddChar k S) (nt : ψ ≠ 1) (P : Polynomial K) (pos : 0 < P.natDegree)
    (cop : p.Coprime P.natDegree) {z : GenericPoint K}
    (root : z ^ Fintype.card k - z = algebraMap (RatFunc K) (GenericPoint K) (value P))
    (T : Finset (Point K 2)) (pole : kloostermanInfinity K ∈ T)
    (O : T → ValuationSubring (GenericPoint K)) (above : ∀ x : T,
      (O x).comap (algebraMap (RatFunc K) (GenericPoint K)) = (parameterPlace x.val).valuationSubring) :
    ∑ x : T, coefficientSwan (O x) (characterLine (ArtinSchreierTwist.character ψ root)) =
      P.natDegree := by
  classical
  let infinityPoint : T := ⟨_, pole⟩
  rw [Finset.sum_eq_single infinityPoint]
  · apply polynomialCharacterSwan_eq_degree ψ nt P pos cop root
    simpa only [infinityPoint, parameterPlace_atInfinity] using above infinityPoint
  · intro x _ other
    apply polynomialCharacterSwan_eq_zero_at_finite ψ P root (parameterPlace x.val) _ (O x) (above x)
    exact fun h ↦ other (Subtype.ext ((parameterPlace_isInfinity x.val).mp h))
  · simp

open EtaleCompactSections
/-- The compact Euler characteristic of the affine coordinate character,
using the absolute Swan conductor at any geometric point over infinity. -/
theorem affineCharacterAbsoluteEuler (K k : Type) [Field K] [IsAlgClosed K] [NeZero (2 : K)]
    [Field k] [Fintype k] [Algebra k K] {S : Type} [Field S] [Finite S] [CharP S 2]
    (ψ : AddChar k S) (nt : ψ ≠ 1) (odd : ringChar k ≠ 2) {z : GenericPoint K}
    (root : z ^ Fintype.card k - z = algebraMap (RatFunc K) (GenericPoint K) RatFunc.X)
    (O : ValuationSubring (GenericPoint K))
    (atPole : O.comap (algebraMap (RatFunc K) (GenericPoint K)) = (infinity K).valuationSubring) :
    coefficientSwan O (characterLine (ArtinSchreierTwist.character ψ root)) = 1 ∧
    (affineCharacterCompactRank K k ψ 0 : ℝ) - affineCharacterCompactRank K k ψ 1 +
      affineCharacterCompactRank K k ψ 2 =
      (2 - Nat.card (punctures K (parameterCompactification K (1 : K[X])).j)) -
        (coefficientSwan O (characterLine (ArtinSchreierTwist.character ψ root))).toReal := by
  let p := ringChar k
  have : Fact p.Prime := ⟨CharP.prime_ringChar k⟩
  let : Algebra (ZMod p) k := ZMod.algebra _ _
  have swan : coefficientSwan O (characterLine (ArtinSchreierTwist.character ψ root)) = 1 := by
    have coord (a : RatFunc K) (ha : a = value (Polynomial.X : K[X]))
        (e : z ^ Fintype.card k - z = algebraMap (RatFunc K) (GenericPoint K) a) :
        coefficientSwan O (characterLine (ArtinSchreierTwist.character ψ e)) = 1 := by
      subst a
      simpa only [natDegree_X, Nat.cast_one] using polynomialCharacterSwan_eq_degree
        (p := p) ψ nt (Polynomial.X : K[X]) (by simp) (by simp) e O atPole
    exact coord _ rfl root
  obtain ⟨_,_,_,_,_,_,_,_,_,finiteSwan,euler⟩ := affineCharacterEuler K k ψ nt odd
  exact ⟨swan, by simpa only [swan, finiteSwan] using euler⟩

end DimensionGrowth.Fourier
