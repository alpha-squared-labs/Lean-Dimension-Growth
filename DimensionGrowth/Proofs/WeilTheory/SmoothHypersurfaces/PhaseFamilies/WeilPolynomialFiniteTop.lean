/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.PhaseFamilies.WeilPolynomialMonodromy
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Cohomology.FermatProjectionFibres
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CurveTopCohomologyCount
import StacksFrontier.AlgebraicGeometry.Curves.AffineLineShiftFiniteEtale

/-! Finite-level geometric top cohomology for nontrivial polynomial phases.
At every precision the geometric group contains a scalar whose difference
from one is a unit. The top-degree coinvariant bound therefore kills H². -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open Stacks.ArtinSchreier Stacks.EtaleCohomology Stacks.GroupCohomology
namespace DimensionGrowth.PhasePair
open ArtinSchreierTwist.SchemeMonodromy
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (ℓ n : ℕ) [Fact ℓ.Prime]
local notation "R" => ZMod (ℓ ^ (n+1))

abbrev phaseLevelReduction : R →+* ZMod ℓ := ZMod.castHom (dvd_pow_self ℓ (by omega : n+1 ≠ 0)) _

private theorem unit_of_reduce_ne_zero (a : R) (h : phaseLevelReduction ℓ n a ≠ 0) : IsUnit a := by
  rw [← a.natCast_zmod_val] at h ⊢
  rw [map_natCast,ne_eq,ZMod.natCast_eq_zero_iff] at h
  exact (ZMod.isUnit_natCast_iff_not_dvd_pow Fact.out (by omega)).2 h

variable {k : Type} [Field k] [Fintype k] (ψ : AddChar k (ZMod (ℓ^(n+1))))

/-- Reduction modulo ℓ detects a nontrivial additive character at any precision. -/
theorem polynomialPhase_residualCharacter_ne_one (nt : ψ ≠ 1) (aux : ℓ ≠ ringChar k) :
    (phaseLevelReduction ℓ n).toMonoidHom.compAddChar ψ ≠ 1 := by
  intro heq
  apply nt
  ext a
  have ha : phaseLevelReduction ℓ n (ψ a) = 1 := DFunLike.congr_fun heq a
  let p := ringChar k
  have hp : p.Prime := CharP.char_is_prime k p
  have nz : (p : ZMod ℓ) ≠ 0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    exact fun h ↦ aux ((Nat.prime_dvd_prime_iff_eq Fact.out hp).mp h)
  have power : ψ a ^ p = 1 := by rw [← ψ.map_nsmul_eq_pow, nsmul_eq_mul, CharP.cast_eq_zero k p, zero_mul, ψ.map_zero_eq_one]
  let c := ∑ j ∈ Finset.range p, ψ a ^ j
  have unit : IsUnit c := unit_of_reduce_ne_zero ℓ n c (by
    simpa only [c, map_sum, map_pow, ha, one_pow, Finset.sum_const, Finset.card_range, nsmul_one] using nz)
  have van : c * (ψ a - 1) = 0 := (geom_sum_mul (ψ a) p).trans (sub_eq_zero.mpr power)
  exact sub_eq_zero.mp (unit.mul_right_inj.mp (van.trans (mul_zero c).symm))

omit [Fact ℓ.Prime] in
private theorem characterCoinvariants {Γ : Type 1} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (χ : Γ →* (R)ˣ) (openKer : IsOpen (χ.ker : Set Γ)) (H : Subgroup Γ)
    (moved : ∃ γ ∈ H, IsUnit ((χ γ : R) - 1)) :
    Subsingleton (Representation.Coinvariants
      ((finiteTypeContinuousModuleRepresentation (R) Γ (characterContinuousModule (R) χ openKer)).comp H.subtype)) := by
  obtain ⟨γ,hγ,u⟩ := moved
  let σ := (finiteTypeContinuousModuleRepresentation (R) Γ (characterContinuousModule (R) χ openKer)).comp H.subtype
  have kill (v : ULift.{1} (R)) : Representation.Coinvariants.mk σ v = 0 := by
    have h := Representation.Coinvariants.mk_self_apply σ (⟨γ,hγ⟩ : H) v
    change Representation.Coinvariants.mk σ ((χ γ : R) • v) = _ at h
    rw [map_smul] at h
    exact u.smul_left_cancel.mp (by rw [sub_smul, one_smul, h, sub_self, smul_zero])
  constructor
  intro a b
  obtain ⟨v,rfl⟩ := Representation.Coinvariants.mk_surjective σ a
  obtain ⟨w,rfl⟩ := Representation.Coinvariants.mk_surjective σ b
  exact (kill v).trans (kill w).symm

private theorem polynomialLineGeometricallyConnected (k : Type) [Field k] :
    GeometricallyConnected (Spec.algebraMap k k[X]) := by
  constructor
  intro E _ y Z a b sq
  let : Algebra k E := (Spec.preimage y).hom.toAlgebra
  have eq : Spec.map (CommRingCat.ofHom (algebraMap k E)) = y := Spec.map_preimage _
  rw [← eq] at sq
  exact (Scheme.homeoOfIso sq.isoPullback).connectedSpace_iff.mpr
    (Stacks.GenericFiniteEtale.connectedSpace_pullback_specMap_polynomial k E)

variable (B : BigEtaleSite.{0}) (P : k[X])
local notation "K" => AlgebraicClosure k
local notation "z" => polynomialGenericPoint k (K) (AlgebraicClosure (RatFunc (K)))
local notation "U" => specObject (Polynomial k) B (schemeSizeBelow_spec_polynomial k B)
local notation "f" => Spec.algebraMap k k[X]

/-- At every prime-power precision the actual geometric compact H² on the
arithmetic line vanishes for a nontrivial phase of degree prime to p. -/
theorem polynomialPhase_finiteTop (j : CompactificationOf (Over.mk (f))) (pos : 0 < P.natDegree)
    (tame : ¬ringChar k ∣ P.natDegree) (nt : ψ ≠ 1) (aux : ℓ ≠ ringChar k) :
    Subsingleton ((compactSupportSheafCohomology (R) (f) j (K) 2).obj
      (phaseLevelSheaf (R) ψ B (schemeSizeBelow_spec_polynomial k B) (z) P)) := by
  let p := ringChar k
  let : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  have : IsCurve k (f) := Stacks.GenericFiniteEtale.isCurve_specMap_polynomial k
  have : Smooth (f) := (Stacks.GenericFiniteEtale.smoothOfRelativeDimension_specMap_polynomial k).smooth
  let χ := artinSchreierCharacter k k[X] P ψ (z) (fibreLift (k := k) P (z))
  let hc := isOpen_ker_artinSchreierCharacter k k[X] P (R) ψ (z) (fibreLift (k := k) P (z))
  let H := (etaleFundamentalGroupMap (f) (z)).toMonoidHom.ker
  have moved : ∃ γ ∈ H, IsUnit ((χ γ : R) - 1) := by
    let ψ₀ := (phaseLevelReduction ℓ n).toMonoidHom.compAddChar ψ
    obtain ⟨γ,hγ,notOne⟩ := polynomialPhase_geometricMoved (K) (AlgebraicClosure (RatFunc (K))) P pos tame ψ₀
      (polynomialPhase_residualCharacter_ne_one ℓ n ψ nt aux)
    refine ⟨γ,hγ,unit_of_reduce_ne_zero ℓ n _ ?_⟩
    rw [map_sub, map_one, sub_ne_zero]
    exact fun h ↦ notOne (Units.ext h)
  let M := characterContinuousModule (R) χ hc
  have := characterCoinvariants ℓ n χ hc H moved
  have invℓ : (ℓ : (K)) ≠ 0 := by
    rw [ne_eq,CharP.cast_eq_zero_iff (K) p]
    exact fun h ↦ aux ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Fact.out).mp h).symm
  have h := finite_and_natCard_compactSupportSheafCohomology_two_lisseEtaleSheaf_le_coinvariants
    B (U) (f) j (K) (ℓ^(n+1)) p (by simpa using isUnit_iff_ne_zero.mpr (pow_ne_zero (n+1) invℓ))
    (polynomialLineGeometricallyConnected k) (z) M
  exact (@Finite.card_le_one_iff_subsingleton _ h.1).mp (h.2.trans (by
    change Nat.card (Representation.Coinvariants ((finiteTypeContinuousModuleRepresentation (R) _ M).comp H.subtype)) ≤ 1
    exact Nat.card_unique.le))
end DimensionGrowth.PhasePair
