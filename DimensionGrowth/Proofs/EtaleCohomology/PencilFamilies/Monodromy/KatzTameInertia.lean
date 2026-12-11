/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Instances.ZMod
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.RingTheory.ZMod.LocalRing
import TauCeti.Data.ZMod.MulCastHom
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Ultra.Basic

/-! Katz, *Estimates for “singular” exponential sums*, Lemma 7, p. 882.
The two rank criteria exclude p from the order of every congruence
quotient of the integral general linear group. This tests a continuous
wild action on the entire lattice. -/

@[expose] public noncomputable section
open Matrix
open scoped MatrixGroups Classical

namespace DimensionGrowth.Katz

variable {ℓ p d : ℕ} [hℓ : Fact ℓ.Prime] [hp : Fact p.Prime]

private theorem no_residue_factor
    (rank : ℓ ^ d < p ∨ d < orderOf (ℓ : ZMod p)) {j : ℕ} (pos : 0 < j) (small : j ≤ d) :
    ¬ p ∣ ℓ ^ j - 1 := by
  have positive := pow_pos hℓ.out.pos j
  rcases rank with large | large
  · exact Nat.not_dvd_of_pos_of_lt (by have := Nat.one_lt_pow pos.ne' hℓ.out.one_lt; omega)
      ((Nat.sub_le _ _).trans_lt ((Nat.pow_le_pow_right hℓ.out.pos small).trans_lt large))
  · intro h
    have eq := (ZMod.natCast_eq_zero_iff (ℓ ^ j - 1) p).2 h
    rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_one, sub_eq_zero] at eq
    exact (not_le_of_gt large) ((Nat.le_of_dvd pos (orderOf_dvd_of_pow_eq_one eq)).trans small)

/-- The order of the residual general linear group is prime to p under
either the size or the multiplicative-order hypothesis of Lemma 7. -/
theorem residue_card_coprime (different : ℓ ≠ p)
    (rank : ℓ ^ d < p ∨ d < orderOf (ℓ : ZMod p)) :
    p.Coprime (Nat.card (GL (Fin d) (ZMod ℓ))) := by
  rw [TauCeti.natCard_GL_fin, Nat.card_zmod]
  apply Nat.Coprime.mul_right (((Nat.coprime_primes hp.out hℓ.out).2 different.symm).pow_right _)
  apply Nat.coprime_prod_right_iff.mpr
  intro i hi
  exact hp.out.coprime_iff_not_dvd.mpr (no_residue_factor rank (Nat.succ_pos i)
    (Finset.mem_range.mp hi))

/-- The congruence kernel adds only powers of ℓ at every positive precision. -/
theorem congruence_card_coprime (different : ℓ ≠ p)
    (rank : ℓ ^ d < p ∨ d < orderOf (ℓ : ZMod p)) (n : ℕ) :
    p.Coprime (Nat.card (GL (Fin d) (ZMod (ℓ ^ (n + 1))))) := by
  let f := ZMod.castHom (dvd_pow_self ℓ (Nat.succ_ne_zero n)) (ZMod ℓ)
  let : IsLocalHom f := ZMod.isLocalHom_castHom_pow (Nat.succ_ne_zero n)
  rw [Matrix.natCard_GL_eq_natCard_ker_pow_mul f (ZMod.castHom_surjective _)]
  have size : Nat.card (RingHom.ker f) = ℓ ^ n := ZMod.natCard_ker_castHom ℓ (pow_succ ℓ n).symm hℓ.out.ne_zero
  rw [size]
  exact ((((Nat.coprime_primes hp.out hℓ.out).2 different.symm).pow_right n).pow_right _).mul_right
    (residue_card_coprime different rank)

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ]

omit hp in
private theorem trivial_of_open_kernel {G : Type*} [Group G] (ρ : Γ →* G)
    (kerOpen : IsOpen (ρ.ker : Set Γ))
    (wild : ∀ U : OpenNormalSubgroup Γ, IsPGroup p (Γ ⧸ U.toSubgroup))
    (coprime : p.Coprime (Nat.card G)) (g : Γ) : ρ g = 1 := by
  let U : OpenNormalSubgroup Γ := ⟨⟨ρ.ker,kerOpen⟩,inferInstance⟩
  have group : IsPGroup p ρ.range := (wild U).of_equiv (QuotientGroup.quotientKerEquivRange ρ)
  obtain ⟨m,hm⟩ := group ⟨ρ g,g,rfl⟩
  apply orderOf_eq_one_iff.mp
  exact Nat.eq_one_of_dvd_coprimes (coprime.pow_left m)
    (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hm)) (orderOf_dvd_natCard _)

private theorem reduction_continuous (n : ℕ) : Continuous (PadicInt.toZModPow (p := ℓ) n) := by
  apply IsLocallyConstant.continuous
  apply IsLocallyConstant.iff_isOpen_fiber_apply.mpr
  intro x
  have ball : (PadicInt.toZModPow n) ⁻¹' {PadicInt.toZModPow n x} =
      Metric.closedBall x ((ℓ : ℝ) ^ (-n : ℤ)) := by
    ext y
    rw [Set.mem_preimage, Set.mem_singleton_iff, Metric.mem_closedBall, dist_eq_norm,
      PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
      map_sub, sub_eq_zero]
  exact ball ▸ IsUltrametricDist.isOpen_closedBall x (zpow_ne_zero _ (Nat.cast_ne_zero.mpr hℓ.out.ne_zero))

/-- The finite-coefficient assertion for continuous pro-p inertia. -/
theorem residual_action_trivial (different : ℓ ≠ p)
    (rank : ℓ ^ d < p ∨ d < orderOf (ℓ : ZMod p))
    (wild : ∀ U : OpenNormalSubgroup Γ, IsPGroup p (Γ ⧸ U.toSubgroup))
    (ρ : Γ →* GL (Fin d) (ZMod ℓ)) (cont : Continuous ρ) (g : Γ) : ρ g = 1 := by
  apply trivial_of_open_kernel ρ _ wild (residue_card_coprime different rank)
  exact (isOpen_discrete ({1} : Set (GL (Fin d) (ZMod ℓ)))).preimage cont

/-- A continuous pro-p action fixes every vector of an ℓ-adic lattice.
Reduction at all precisions uses a single integral representation. -/
theorem integral_action_trivial (different : ℓ ≠ p)
    (rank : ℓ ^ d < p ∨ d < orderOf (ℓ : ZMod p))
    (wild : ∀ U : OpenNormalSubgroup Γ, IsPGroup p (Γ ⧸ U.toSubgroup))
    (ρ : Γ →* GL (Fin d) ℤ_[ℓ]) (cont : Continuous ρ) (g : Γ) : ρ g = 1 := by
  have level (n : ℕ) : GeneralLinearGroup.map (PadicInt.toZModPow (p := ℓ) (n+1)) (ρ g) = 1 := by
    let red := GeneralLinearGroup.map (n := Fin d) (PadicInt.toZModPow (p := ℓ) (n+1))
    apply trivial_of_open_kernel (red.comp ρ) _ wild (congruence_card_coprime different rank n)
    have continuity : Continuous red :=
      Continuous.units_map _ (continuous_id.matrix_map (reduction_continuous _))
    exact (isOpen_discrete ({1} : Set (GL (Fin d) (ZMod (ℓ^(n+1)))))).preimage (continuity.comp cont)
  apply Units.ext
  apply Matrix.ext
  intro i j
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  cases n with
  | zero =>
    have : Subsingleton (ZMod (ℓ ^ 0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _
  | succ n =>
    exact (congrArg (fun u : GL (Fin d) (ZMod (ℓ^(n+1))) ↦ u.val i j) (level n)).trans
      (congrArg (fun u : GL (Fin d) (ZMod (ℓ^(n+1))) ↦ u.val i j)
        (map_one (GeneralLinearGroup.map (n := Fin d) (PadicInt.toZModPow (p := ℓ) (n+1)))).symm)

end DimensionGrowth.Katz
