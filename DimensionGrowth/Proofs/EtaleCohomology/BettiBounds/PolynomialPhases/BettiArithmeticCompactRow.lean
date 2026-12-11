/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionArithmeticTrace
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.HyperplaneSections.BettiSectionTraceFlag
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CanonicalFrobeniusIso

/-! Frobenius rows made of the actual rational compact groups. The
dimension bound restricts the alternating trace to degrees zero to twice
the dimension, before applying the arithmetic degree estimate. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.SmallEtale
open Stacks.EtaleCohomology Stacks.Frobenius
open scoped Classical
namespace DimensionGrowth.BettiPhaseGraph
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (B : BigEtaleSite.{0}) (X : B.Scheme) (ℓ : ℕ) [Fact ℓ.Prime]
  [adj : ∀ (n : ℕ) (S T : B.Scheme) (f : T ⟶ S),
    ((AlgebraicGeometry.smallEtaleBaseChange B f).sheafPushforwardContinuous
      (ModuleCat.{1} (ZMod (ℓ ^ (n + 1)))) (SmallEtale.topology B S.obj S.property)
      (SmallEtale.topology B T.obj T.property)).IsRightAdjoint]
  [shV : ∀ (n : ℕ) (T : B.Scheme) (V : SmallEtale B T.obj T.property),
    HasWeakSheafify ((SmallEtale.topology B T.obj T.property).over V) (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))]
  [shT : ∀ (n : ℕ) (T : B.Scheme), HasWeakSheafify (SmallEtale.topology B T.obj T.property)
    (ModuleCat.{1} (ZMod (ℓ ^ (n + 1))))]
  {k : Type} [Field k] [Fintype k] (f : X.obj ⟶ Spec (.of k)) [LocallyOfFiniteType f]
  [QuasiCompact f] [IsSeparated f] [IsNoetherian X.obj] (j : CompactificationOf (Over.mk f))
  (p a : ℕ) [Fact p.Prime] [CharP k p] (card : Fintype.card k = p ^ a)
  (aux : ℓ ≠ p) (F : LAdicSheaf.{0,1} B X ℓ)
local notation "H" i:arg => LAdicSheaf.rationalGeometricCompactlySupportedCohomology B X ℓ f j (AlgebraicClosure k) F i
local notation "Fr" i:arg => LAdicSheaf.rationalGeometricCompactlySupportedFrobenius B X ℓ f j
  (AlgebraicClosure k) p a card F i

def arithmeticCompactRow : SectionFrobeniusRow ℚ_[ℓ] where
  group i := H (i : ℤ)
  finite i := (LAdicSheaf.traceFormula B X ℓ f j (AlgebraicClosure k) p a card aux F).1 i
  frobenius i := (asIso (Fr (i : ℤ))).toLinearEquiv

theorem arithmeticCompactRow_trace (ι : ℚ_[ℓ] →+* ℂ) (d : ℕ) (dim : topologicalKrullDim X.obj ≤ d) (n : ℕ) :
    (arithmeticCompactRow B X ℓ f j p a card aux F).trace ι (2*d) n =
      ι (∑ᶠ i : ℤ, (if Even i then (1 : ℚ_[ℓ]) else -1) * LinearMap.trace ℚ_[ℓ] _ ((Fr i).hom ^ n)) := by
  let v (i : ℤ) := (if Even i then (1 : ℚ_[ℓ]) else -1) * LinearMap.trace ℚ_[ℓ] _ ((Fr i).hom ^ n)
  let e : ℕ ↪ ℤ := ⟨Nat.cast, Nat.cast_injective⟩
  let S := (Finset.range (2*d+1)).map e
  have supp : Function.support v ⊆ S := by
    intro i nz
    by_contra h
    have out : i < 0 ∨ 2 * (d : ℤ) < i := by
      by_contra! good
      apply h
      exact Finset.mem_map.mpr ⟨i.toNat,Finset.mem_range.mpr (by omega), Int.toNat_of_nonneg good.1⟩
    have z : IsZero (H i) := out.elim
      (LAdicSheaf.isZero_rationalGeometricCompactlySupportedCohomology_of_neg B X ℓ f j (AlgebraicClosure k) F i)
      (LAdicSheaf.isZero_rationalGeometricCompactlySupportedCohomology_of_two_mul_lt B X ℓ f j
        (AlgebraicClosure k) F d dim i)
    have := ModuleCat.subsingleton_of_isZero z
    exact nz (by simp only [v,Subsingleton.elim ((Fr i).hom ^ n) 0,map_zero,mul_zero])
  change _ = ι (∑ᶠ i, v i)
  rw [finsum_eq_sum_of_support_subset _ supp,Finset.sum_map,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (-1:ℂ)^i * ι (LinearMap.trace ℚ_[ℓ] _ ((Fr (i:ℤ)).hom ^ n)) = ι (v (i:ℤ))
  by_cases parity : Even i <;> simp [v,neg_one_pow_eq_ite,parity]

end DimensionGrowth.BettiPhaseGraph
