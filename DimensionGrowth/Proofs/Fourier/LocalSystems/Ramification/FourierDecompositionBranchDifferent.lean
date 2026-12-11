/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module
public import Mathlib.RingTheory.IsGaloisGroup.Defs
public import Mathlib.NumberTheory.RamificationInertia.HilbertTheory
public import TauCeti.RingTheory.DedekindDomain.Different.Tower
import all StacksFrontier.RingTheory.DiscreteValuationRing.Inertia.DecompositionTower

/-! Local coefficients of the different along the decomposition ring in a finite
Galois normalization. The stabilizer is taken at the selected upstairs prime. -/
public noncomputable section
namespace DimensionGrowth.Fourier
open IsDedekindDomain
open scoped Pointwise
attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

section Decomposition
variable (A R B G : Type*) [CommRing A] [CommRing R] [CommRing B]
  [IsDedekindDomain A] [IsDedekindDomain R] [IsDedekindDomain B]
  [Algebra A R] [Algebra R B] [Algebra A B] [IsScalarTower A R B]
  [Module.Finite A R] [Module.Finite R B] [Module.IsTorsionFree A R]
  [Module.IsTorsionFree R B] [Module.IsTorsionFree A B]
  [Group G] [Finite G] [MulSemiringAction G B] [galois : IsGaloisGroup G A B]
  (Q : HeightOneSpectrum B) [decomp : IsGaloisGroup (MulAction.stabilizer G Q.asIdeal) R B]

include galois decomp

omit [Module.IsTorsionFree A R] in
/-- The contracted branch in the decomposition ring is unramified over the original
base. Residue characteristic and residue-field perfection are unrestricted. -/
theorem decompositionBranch_unramified : Algebra.IsUnramifiedAt A (Q.asIdeal.under R) := by
  have : Module.Finite A B := .trans R B
  obtain ⟨he,hf⟩ := IsDiscreteValuationRing.ramificationIdx_and_inertiaDeg_eq_one_of_stabilizer A R B G Q.asIdeal
  let q := Q.asIdeal.under R
  let := Localization.AtPrime.algebraOfLiesOver (q.under A) q
  change q.inertiaDeg A = 1 at hf
  rw [Ideal.inertiaDeg_def, Algebra.finrank_eq_one_iff_bijective_algebraMap] at hf
  have : Algebra.IsSeparable (q.under A).ResidueField q.ResidueField :=
    ⟨fun z ↦ by obtain ⟨t,rfl⟩ := hf.surjective z; exact isSeparable_algebraMap t⟩
  exact Ideal.ramificationIdx_eq_one_iff_of_isSeparable.mp he

variable [Algebra.IsSeparable (FractionRing A) (FractionRing B)]

/-- The coefficient of the actual Dedekind different and the ramification index at
the selected prime are unchanged on replacing the base by its decomposition ring. -/
theorem decompositionBranch_different_index :
    multiplicity Q.asIdeal (differentIdeal A B) = multiplicity Q.asIdeal (differentIdeal R B) ∧
    Q.asIdeal.ramificationIdx A = Q.asIdeal.ramificationIdx R := by
  have : Module.Finite A B := .trans R B
  let q := Q.under R
  have : Algebra.IsSeparable (FractionRing A) (FractionRing R) :=
    Algebra.isSeparable_tower_bot_of_isSeparable (FractionRing A) (FractionRing R) (FractionRing B)
  have hu := decompositionBranch_unramified A R B G Q
  have : Algebra.IsUnramifiedAt A q.asIdeal := hu
  have : Q.asIdeal.LiesOver q.asIdeal := ⟨rfl⟩
  have hd : multiplicity q.asIdeal (differentIdeal A R) = 0 := multiplicity_eq_zero_of_not_dvd (not_dvd_differentIdeal_iff.mpr hu)
  have he := Ideal.ramificationIdx_eq_one_of_isUnramifiedAt (R := A) (p := q.asIdeal) 
  constructor
  · simpa only [hd,mul_zero,add_zero] using TauCeti.multiplicity_differentIdeal_tower A q Q
  · simpa only [he,one_mul,mul_one] using Ideal.ramificationIdx_tower (R := A) q.asIdeal Q.asIdeal
end Decomposition
section Intermediate
variable (A M R S B G : Type*)
  [CommRing A] [CommRing M] [CommRing R] [CommRing S] [CommRing B]
  [IsDedekindDomain A] [IsDedekindDomain M] [IsDedekindDomain R]
  [IsDedekindDomain S] [IsDedekindDomain B]
  [Algebra A B] [Algebra A M] [Algebra A R] [Algebra M B]
  [Algebra R B] [Algebra S B] [Algebra M S] [Algebra R S]
  [IsScalarTower A M B] [IsScalarTower A R B] [IsScalarTower M S B] [IsScalarTower R S B]
  [Module.Finite A M] [Module.Finite A R] [Module.Finite M S]
  [Module.Finite R S] [Module.Finite S B]
  [Module.IsTorsionFree A M] [Module.IsTorsionFree A R] [Module.IsTorsionFree A B]
  [Module.IsTorsionFree M S] [Module.IsTorsionFree R S] [Module.IsTorsionFree S B]
  [Module.IsTorsionFree M B] [Module.IsTorsionFree R B]
  [Algebra.IsSeparable (FractionRing A) (FractionRing B)]
  [Group G] [Finite G] [MulSemiringAction G B] [gA : IsGaloisGroup G A B]
  (Q : HeightOneSpectrum B) (H : Subgroup G)
  [gM : IsGaloisGroup H M B]
  [gR : IsGaloisGroup (MulAction.stabilizer G Q.asIdeal) R B]
  [gS : IsGaloisGroup (MulAction.stabilizer H Q.asIdeal) S B]

include gA gM gR gS in
/-- At a selected branch of a finite Galois normalization, the different coefficient
and the ramification index in the arbitrary intermediate ring fixed by H are those
of the local extension between the two decomposition rings. -/
theorem intermediateBranch_different_index :
    let eM := Q.asIdeal.under M
    let eS := Q.asIdeal.under S
    multiplicity eM (differentIdeal A M) = multiplicity eS (differentIdeal R S) ∧
      eM.ramificationIdx A = eS.ramificationIdx R := by
  have : Module.Finite M B := .trans S B
  have : Module.Finite R B := .trans S B
  have : Algebra.IsSeparable (FractionRing M) (FractionRing B) :=
    Algebra.isSeparable_tower_top_of_isSeparable (FractionRing A) (FractionRing M) (FractionRing B)
  have : Algebra.IsSeparable (FractionRing R) (FractionRing B) :=
    Algebra.isSeparable_tower_top_of_isSeparable (FractionRing A) (FractionRing R) (FractionRing B)
  let qM := Q.under M
  let qS := Q.under S
  have : Q.asIdeal.LiesOver qM.asIdeal := ⟨rfl⟩
  have : Q.asIdeal.LiesOver qS.asIdeal := ⟨rfl⟩
  obtain ⟨dA,eA⟩ := decompositionBranch_different_index A R B G Q
  obtain ⟨dM,eM⟩ := decompositionBranch_different_index M S B H Q
  have tdA := TauCeti.multiplicity_differentIdeal_tower A qM Q
  have tdR := TauCeti.multiplicity_differentIdeal_tower R qS Q
  have teA := Ideal.ramificationIdx_tower (R := A) qM.asIdeal Q.asIdeal
  have teR := Ideal.ramificationIdx_tower (R := R) qS.asIdeal Q.asIdeal
  rw [dA,tdR, dM,eM] at tdA
  rw [eA,teR,eM] at teA
  have hpos := Ideal.ramificationIdx_pos S Q.asIdeal
  constructor
  · exact Nat.eq_of_mul_eq_mul_left hpos (Nat.add_left_cancel tdA.symm)
  · exact Nat.eq_of_mul_eq_mul_right hpos teA.symm
end Intermediate

end DimensionGrowth.Fourier
