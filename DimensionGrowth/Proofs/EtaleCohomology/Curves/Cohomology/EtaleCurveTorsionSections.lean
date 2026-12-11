/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Cohomology.EtaleCurveBoundedRepresentatives

/-! The bounded ordinary linear system in which functions representing
geometric two-torsion classes live. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Module
open TauCeti.AlgebraicGeometry (WeilDivisor)
namespace DimensionGrowth.EtaleCompactSections

variable {k : Type} [Field k] [IsAlgClosed k] {C : Scheme.{0}} [IsIntegral C] [IsNoetherian C]
  [Algebra k C.functionField] (f : C ⟶ Spec (.of k)) [IsProper f]
  (scalars : algebraMap k C.functionField = EtaleField.functionFieldConstants f)
  (dim : topologicalKrullDim C = 1)
  (regular : ∀ x : closedPoints C, IsDiscreteValuationRing (C.presheaf.stalk x.val))

/-- Rational functions with poles bounded by a fixed ordinary divisor. -/
def ordinaryDivisorSections (D : WeilDivisor (closedPoints C)) : Submodule k C.functionField :=
  Submodule.span k {w | w ≠ 0 → ∀ x : closedPoints C, -D.coeff x ≤ C.ord w x.val}

omit [IsAlgClosed k] [IsProper f] in
include regular scalars in
theorem mem_ordinaryDivisorSections_iff (D : WeilDivisor (closedPoints C)) (w : C.functionField) :
    w ∈ ordinaryDivisorSections (k := k) D ↔
      (w ≠ 0 → ∀ x : closedPoints C, -D.coeff x ≤ C.ord w x.val) :=
  ⟨fun hw ↦ ordinarySectionBounds_span f scalars regular D _ (fun _ h ↦ h) w hw,
    fun h ↦ Submodule.subset_span h⟩

include dim regular scalars in
/-- The full linear system has dimension at most `max(deg D + 1,0)`. -/
theorem finite_ordinaryDivisorSections (D : WeilDivisor (closedPoints C)) :
    FiniteDimensional k (ordinaryDivisorSections (k := k) D) ∧
      finrank k (ordinaryDivisorSections (k := k) D) ≤ (WeilDivisor.degree D + 1).toNat := by
  classical
  let L := ordinaryDivisorSections (k := k) D
  let m := (WeilDivisor.degree D + 1).toNat
  have bounds : ordinarySectionBounds D L :=
    fun w hw ↦ (mem_ordinaryDivisorSections_iff f scalars regular D w).mp hw
  obtain ⟨o,_,closed⟩ := isClosed_univ.exists_closed_singleton (Set.univ_nonempty (α := C))
  let O := WeilDivisor.ofPoint (⟨o,closed⟩ : closedPoints C)
  have degree : WeilDivisor.degree (m • O) = m := by simp [O]
  have rank : Module.rank k L ≤ m := by
    apply rank_le
    intro s independent
    let v (i : s) : C.functionField := (i.val : C.functionField)
    have hi : LinearIndependent k v := independent.map' L.subtype (LinearMap.ker_eq_bot.mpr L.subtype_injective)
    let U := Submodule.span k (Set.range v)
    have inc : U ≤ L := Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact i.val.property)
    have : FiniteDimensional k U := FiniteDimensional.span_of_finite k (Set.finite_range _)
    have hu : ordinarySectionBounds D U := fun w hw ↦ bounds w (inc hw)
    obtain ⟨V,_,_,size,hV⟩ := ordinarySectionBounds_sub_effective f scalars regular D
      (m • O) (nsmul_nonneg (WeilDivisor.ofPoint_nonneg _) _) U hu
    have trivial : V = ⊥ := (Submodule.eq_bot_iff _).mpr fun w hw ↦ by
      by_contra nz
      let a : Additive C.functionFieldˣ := Additive.ofMul (Units.mk0 w nz)
      have heff : 0 ≤ D - m • O + ordinaryClosedPrincipalDivisor C dim a :=
        (WeilDivisor.nonneg_iff _).mpr fun x ↦ by
          rw [WeilDivisor.coeff_add,ordinaryClosedPrincipalDivisor_coeff]
          change 0 ≤ (D - m • O).coeff x + C.ord w x.val
          have := hV w hw nz x
          omega
      have hd := WeilDivisor.degree_nonneg heff
      rw [map_add,map_sub,degree,properCurve_principalDivisor_degree f dim regular,add_zero] at hd
      dsimp [m] at hd
      omega
    rw [trivial,finrank_bot,degree] at size
    have count : finrank k U = s.card := by simpa only [U,Fintype.card_coe] using finrank_span_eq_card hi
    omega
  have finite := Module.finite_of_rank_le_nat rank
  rw [← Module.finrank_eq_rank] at rank
  exact ⟨finite,by exact_mod_cast rank⟩

omit [IsAlgClosed k] [IsProper f] in
include regular scalars dim in
/-- Two functions in the doubled linear system in the same square class
are proportional when the half-divisor has a rigid complete linear system. -/
theorem ordinaryRigid_square_class_proportional
    (A B : WeilDivisor (closedPoints C)) (u w : Additive C.functionFieldˣ)
    (double : ordinaryClosedPrincipalDivisor C dim u = 2 • (A-B))
    (rigid : ∀ z, 0 ≤ A + ordinaryClosedPrincipalDivisor C dim z →
      z.toMul.val ∈ Set.range (EtaleField.functionFieldConstants f))
    (bound : w.toMul.val ^ 2 / u.toMul.val ∈ ordinaryDivisorSections (k := k) (2 • B)) :
    ∃ c : k, w.toMul.val = algebraMap k C.functionField c * u.toMul.val := by
  let p := ordinaryClosedPrincipalDivisor C dim
  have nz := div_ne_zero (pow_ne_zero 2 w.toMul.ne_zero) u.toMul.ne_zero
  have h := (mem_ordinaryDivisorSections_iff f scalars regular (2 • B) _).mp bound nz
  have eff : 0 ≤ A + p (w-u) := (WeilDivisor.nonneg_iff _).mpr fun x ↦ by
    have d := congrArg (fun D : WeilDivisor (closedPoints C) ↦ D.coeff x) double
    change (p u).coeff x = (2 • (A-B)).coeff x at d
    rw [WeilDivisor.coeff_nsmul,WeilDivisor.coeff_sub] at d
    have bounds := h x
    rw [WeilDivisor.coeff_nsmul,C.ord_div x.val (pow_ne_zero _ w.toMul.ne_zero) u.toMul.ne_zero,
      C.ord_pow,← ordinaryClosedPrincipalDivisor_coeff C dim u,← ordinaryClosedPrincipalDivisor_coeff C dim w] at bounds
    rw [WeilDivisor.coeff_add,map_sub,WeilDivisor.coeff_sub]
    change -((2:ℤ) * B.coeff x) ≤ (2:ℤ) * (p w).coeff x - (p u).coeff x at bounds
    omega
  obtain ⟨c,hc⟩ := rigid (w-u) eff
  refine ⟨c,?_⟩
  rw [scalars]
  apply (div_eq_iff u.toMul.ne_zero).mp
  simpa only [toMul_sub,div_eq_mul_inv,Units.val_mul,Units.val_inv_eq_inv_val] using hc.symm

omit [Algebra k C.functionField] in
include f dim regular in
/-- Linear equivalence of bounded effective divisors is detected in a single
fixed linear system: append a common effective divisor to both cycles. -/
theorem ordinaryDivisor_equivalent_iff_common_effective_complement :
    ∃ m : ℕ, ∀ (o : closedPoints C) (N : ℕ) (A B : WeilDivisor (closedPoints C)),
      (m : ℤ) ≤ N - WeilDivisor.degree A →
      ((∃ a, A - B = ordinaryClosedPrincipalDivisor C dim a) ↔
       ∃ (Z : WeilDivisor (closedPoints C)) (v w : Additive C.functionFieldˣ),
         0 ≤ Z ∧ WeilDivisor.degree Z = N - WeilDivisor.degree A ∧
         A + Z = N • WeilDivisor.ofPoint o + ordinaryClosedPrincipalDivisor C dim v ∧
         B + Z = N • WeilDivisor.ofPoint o + ordinaryClosedPrincipalDivisor C dim w) := by
  obtain ⟨m,hm⟩ := geometricCurve_uniform_effective_degree f dim regular
  refine ⟨m,fun o N A B hN ↦ ⟨?_,?_⟩⟩
  · rintro ⟨a,ha⟩
    let D := N • WeilDivisor.ofPoint o - A
    have hd : WeilDivisor.degree D = N - WeilDivisor.degree A := by simp [D]
    obtain ⟨v,hv⟩ := hm D (hd ▸ hN)
    refine ⟨D + ordinaryClosedPrincipalDivisor C dim v,v,v-a,hv,?_,?_,?_⟩
    · rw [map_add,properCurve_principalDivisor_degree f dim regular,hd,add_zero]
    · dsimp only [D]
      abel
    · dsimp only [D]
      rw [map_sub,← ha]
      abel
  · rintro ⟨Z,v,w,_,_,hv,hw⟩
    refine ⟨v-w,?_⟩
    rw [map_sub]
    calc
      A - B = (A+Z) - (B+Z) := by abel
      _ = _ := by rw [hv,hw]; abel

end DimensionGrowth.EtaleCompactSections
