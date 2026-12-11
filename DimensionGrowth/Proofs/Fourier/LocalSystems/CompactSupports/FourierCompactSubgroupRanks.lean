/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierCompactCyclotomicRanks
public import DimensionGrowth.Proofs.Fourier.GeometricModels.Coverings.FourierCyclicFixedRanks
public import DimensionGrowth.Proofs.Fourier.LocalSystems.CompactSupports.FourierCompactCurveGenus

/-! Character ranks of the punctured covering curve from the invariant ranks
of every subgroup of its cyclic group of deck transformations. -/
public noncomputable section
open AlgebraicGeometry Stacks.Curves CategoryTheory Module
namespace DimensionGrowth.Fourier
open EtaleCompactSections
set_option quotPrecheck false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V X : Scheme.{0}} (j : V ⟶ X) [IsOpenImmersion j] [Finite {x : X // x ∉ Set.range j}]
    {K S : Type} [Field K] [IsAlgClosed K] [NeZero (2:K)] [Field S] [Finite S] [CharP S 2]
    (f : X ⟶ Spec (.of K)) [IsCurve K f] [Smooth f] [IsProper f] (b : X ≅ X)
    (pres : ∀ x, x ∈ Set.range j ↔ b.hom x ∈ Set.range j)
local instance cyclicTestsBinaryAlgebra : Algebra (ZMod 2) S :=
  (ZMod.castHom (by decide : 2 ∣ 2) S).toAlgebra
local notation "T" => compactBinaryDeckEnd j b pres
local notation "U" => binaryOrdinaryFirstPullback b



variable (w : b.hom ≫ f = f) {m : ℕ} (hm : 1 < m) (odd : Odd m)
  (period : (CategoryTheory.End.of b.hom)^m = 1) {ζ : S} (root : IsPrimitiveRoot ζ m)
local notation "A" => (T).baseChange S
local notation "rk" n:arg => finrank S (Module.End.eigenspace (A) (ζ^(m/n)))

include root in
omit [Finite S] [CharP S 2] in
private theorem primitiveDivisorPower {n : ℕ} (hn : 0 < m) (h : n ∣ m) :
    IsPrimitiveRoot (ζ^(m/n)) n := by
  have pos := Nat.div_pos (Nat.le_of_dvd hn h) (Nat.pos_of_dvd_of_pos h hn)
  have pow := root.pow_of_dvd pos.ne' (Nat.div_dvd_of_dvd h)
  rwa [Nat.div_div_self h hn.ne'] at pow

include f w odd hm period root in
/-- For each subgroup, the actual fixed compact rank is the sum of the
primitive ranks, weighted by the number of characters of that order. -/
theorem compactFixedRank_eq_totient_sum {d : ℕ} (hd : d ∣ m) :
    finrank S (Module.End.eigenspace ((A)^d) 1) = ∑ n ∈ d.divisors, n.totient * rk n := by
  classical
  have pos : 0 < m := by omega
  have dpos := Nat.pos_of_dvd_of_pos hd pos
  have card := compactBinaryFirst_card_genus f j
  have : Finite (binaryCompactFirst j) := Nat.finite_of_card_ne_zero (card.trans_ne (by positivity))
  have : Module.Finite (ZMod 2) (binaryCompactFirst j) := Module.Finite.of_finite
  have dim : topologicalKrullDim X ≤ 1 := (IsCurve.topologicalKrullDim_eq_one (f:=f)).le
  rw [fixedRank_eq_sum_primitive (A) dpos (primitiveDivisorPower root pos hd)]
  apply Finset.sum_congr rfl
  intro n mem
  have npos := Nat.pos_of_mem_divisors mem
  have dvd := (Nat.mem_divisors.mp mem).1.trans hd
  have prim := primitiveDivisorPower root pos dvd
  calc
    _ = ∑ _x ∈ primitiveRoots n S, rk n := Finset.sum_congr rfl (fun x hx ↦
      compactFirstCyclotomicRanks j f b pres dim w hm odd period npos dvd ((mem_primitiveRoots npos).mp hx) prim)
    _ = _ := by simp [prim.card_primitiveRoots]

include f w odd hm period root in
/-- Any predicted primitive ranks agreeing with the fixed ranks on every
subgroup give the correct rank of each actual compact character space. -/
theorem compactCharacterRank_of_subgroupTests (predicted : ℕ → ℤ)
    (tests : ∀ d, d ∣ m → (finrank S (Module.End.eigenspace ((A)^d) 1) : ℤ) =
      ∑ n ∈ d.divisors, (n.totient : ℤ) * predicted n)
    {n : ℕ} (dvd : n ∣ m) {x : S} (hx : IsPrimitiveRoot x n) :
    (finrank S (Module.End.eigenspace (A) x) : ℤ) = predicted n := by
  have pos : 0 < m := by omega
  have np := Nat.pos_of_dvd_of_pos dvd pos
  let delta (n : ℕ) : ℤ := (rk n : ℤ) - predicted n
  have van (d : ℕ) (hd : d ∣ m) (_ : 0 < d) : ∑ n ∈ d.divisors, (n.totient : ℤ) * delta n = 0 := by
    have actual := congrArg (Nat.cast : ℕ → ℤ) (compactFixedRank_eq_totient_sum j f b pres w hm odd period root hd)
    push_cast at actual
    simp only [delta,mul_sub,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (actual.symm.trans (tests d hd))
  have sub := cyclicEuler_eq_of_subgroupTests delta van dvd np
  have dim : topologicalKrullDim X ≤ 1 := (IsCurve.topologicalKrullDim_eq_one (f:=f)).le
  rw [compactFirstCyclotomicRanks j f b pres dim w hm odd period np dvd hx (primitiveDivisorPower root pos dvd)]
  exact sub_eq_zero.mp sub
end DimensionGrowth.Fourier
