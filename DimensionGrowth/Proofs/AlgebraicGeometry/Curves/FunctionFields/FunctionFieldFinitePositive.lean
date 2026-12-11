/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
/-
The prime-power induction adapts the Tau Ceti contributors' argument in
TateCohomology/TrivialityCriterion, commit 76161b5b, Apache 2.0.
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.FunctionFields.FunctionFieldFiniteGaloisUnits
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.FunctionFields.FunctionFieldFiniteSylowDetection
public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.FunctionFields.FunctionFieldFiniteInflation
public import Mathlib.GroupTheory.Nilpotent

/-! Ordinary cohomology in every positive degree for the units in a finite
Galois extension of an algebraic extension of a geometric rational function
field. The finite-group argument uses the positive-degree part of Tate's
criterion (Milne, *Class Field Theory*, II, Theorem 3.10). -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits groupCohomology Rep
namespace DimensionGrowth.FunctionFieldTsen
section FiniteGroup
variable {k G : Type} [CommRing k] [Group G] [Finite G]

private theorem primePower_vanishing (A : Rep k G) (p : ℕ) [Fact p.Prime]
    (low : ∀ S : Subgroup G, IsZero (groupCohomology (res S.subtype A) 1) ∧
      IsZero (groupCohomology (res S.subtype A) 2))
    (S : Subgroup G) (hS : IsPGroup p S) (n : ℕ) :
    IsZero (groupCohomology (res S.subtype A) (n+1)) := by
  induction hN : Nat.card S using Nat.strong_induction_on generalizing S n with
  | _ N ih =>
    subst hN
    rcases IsPGroup.card_eq_or_dvd hS with hcard | hdvd
    · have : Subsingleton S := (Nat.card_eq_one_iff_unique.1 hcard).1
      exact isZero_groupCohomology_succ_of_subsingleton _ n
    have := IsPGroup.isNilpotent hS
    obtain ⟨T, hTindex, hT⟩ := Group.IsNilpotent.exists_normal_index_eq_of_dvd_card hdvd
    have hlt : Nat.card (T.map S.subtype) < Nat.card S := by
      rw [Subgroup.card_map_of_injective S.subtype_injective, ← T.card_mul_index, hTindex]
      exact lt_mul_right Nat.card_pos (Fact.out : p.Prime).one_lt
    have hTp : IsPGroup p (T.map S.subtype) := IsPGroup.to_le hS (Subgroup.map_subtype_le T)
    have hTzero (m : ℕ) : IsZero (groupCohomology (res T.subtype (res S.subtype A)) (m+1)) :=
      (ih _ hlt (T.map S.subtype) hTp m rfl).of_iso <|
        groupCohomology.mapIso (T.equivMapOfInjective S.subtype S.subtype_injective)
          (LinearEquiv.refl k _) (fun _ => rfl) (m+1)
    have : IsCyclic (S ⧸ T) := isCyclic_of_prime_card (p:=p) (by rw [← hTindex, Subgroup.index])
    have test := finite_normal_acyclic_iff T (res S.subtype A) hTzero
    exact (test n).mpr <| finiteCyclic_positive_vanishing _ ((test 0).mp (low S).1)
      ((test 1).mp (low S).2) n

/-- Tate's ordinary cohomological triviality test in degrees one and two
on the restrictions to all subgroups of a finite group. -/
theorem finite_positive_of_subgroup_low (A : Rep k G)
    (low : ∀ S : Subgroup G, IsZero (groupCohomology (res S.subtype A) 1) ∧
      IsZero (groupCohomology (res S.subtype A) 2)) (n : ℕ) :
    IsZero (groupCohomology A (n+1)) := by
  exact finite_sylow_detect A _ fun p _ P ↦ primePower_vanishing A p low _ P.isPGroup n

end FiniteGroup

variable (k K L : Type) [Field k] [IsAlgClosed k] [Field K] [Algebra (RatFunc k) K]
  [Algebra.IsAlgebraic (RatFunc k) K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]

include k in
/-- Units in *each* finite Galois extension are acyclic in all positive
ordinary group cohomology degrees over a geometric one-variable field. -/
theorem finite_units_positive (n : ℕ) :
    IsZero (groupCohomology (Rep.ofMulDistribMulAction Gal(L/K) Lˣ) (n+1)) :=
  finite_positive_of_subgroup_low _ (finite_units_subgroup_low k K L) n

include k in
/-- Every positive-degree cocycle in the inhomogeneous bar complex of
the actual Galois unit action has a primitive in the same extension. -/
theorem finite_units_cocycle_primitive (n : ℕ)
    (z : (Fin (n+1) → Gal(L/K)) → Additive Lˣ)
    (hz : inhomogeneousCochains.d (Rep.ofMulDistribMulAction Gal(L/K) Lˣ) (n+1) z = 0) :
    ∃ b : (Fin n → Gal(L/K)) → Additive Lˣ,
      inhomogeneousCochains.d (Rep.ofMulDistribMulAction Gal(L/K) Lˣ) n b = z := by
  let C := groupCohomology.inhomogeneousCochains (Rep.ofMulDistribMulAction Gal(L/K) Lˣ)
  have ex : C.ExactAt (n+1) :=
    (C.exactAt_iff_isZero_homology _).mpr (finite_units_positive k K L n)
  have h := (C.exactAt_iff' (i:=n) (j:=n+1) (k:=n+2) (by simp) (by simp)).mp ex
  have hk : z ∈ ((C.sc' n (n+1) (n+2)).g.hom).ker := by
    change C.d (n+1) (n+2) z = 0
    rw [show C.d (n+1) (n+2) = _ from groupCohomology.inhomogeneousCochains.d_def _ _]
    exact hz
  obtain ⟨b,hb⟩ := (ShortComplex.moduleCat_exact_iff_ker_sub_range _).mp h hk
  refine ⟨b,?_⟩
  change C.d n (n+1) b = z at hb
  rw [show C.d n (n+1) = _ from groupCohomology.inhomogeneousCochains.d_def _ _] at hb
  exact hb

end DimensionGrowth.FunctionFieldTsen
