/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Divisors.EtaleCurvePrincipalDegree

/-! Minimal effective representatives of ordinary divisor classes. At a closed
point of a geometric curve the residue field is the ground field, so a
nonconstant section regular there can be translated to vanish there. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry (WeilDivisor)
namespace DimensionGrowth.EtaleCompactSections

variable {k : Type} [Field k] [IsAlgClosed k] {C : Scheme.{0}} [IsIntegral C]
  (f : C ⟶ Spec (.of k)) [LocallyOfFiniteType f]

omit [IsIntegral C] in
/-- The actual constants map to the stalk surjects onto the closed residue field. -/
theorem curveStalkConstants_residue_surjective (x : closedPoints C) :
    Function.Surjective ((IsLocalRing.residue (C.presheaf.stalk x.val)).comp
      (curveStalkConstants f x.val)) := by
  let := Algebra.compHom (C.residueField x.val)
    ((C.Γevaluation x.val).hom.comp ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom)
  have rank := (f.residueDegree_eq_finrank x.val).symm.trans (geometricCurveClosed_residueDegree f x)
  exact (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp rank).surjective

variable [IsNoetherian C] (dim : topologicalKrullDim C = 1)
  (regular : ∀ x : closedPoints C, IsDiscreteValuationRing (C.presheaf.stalk x.val))

include regular in
/-- If no effective member of the complete linear system of an effective divisor
contains the base point, all rational functions giving effective members are constants. -/
theorem ordinarySection_constant_of_no_member_through
    (A : WeilDivisor (closedPoints C)) (o : closedPoints C) (heff : 0 ≤ A)
    (missing : ∀ b, ¬ WeilDivisor.ofPoint o ≤ A + ordinaryClosedPrincipalDivisor C dim b)
    (a : Additive C.functionFieldˣ) (ha : 0 ≤ A + ordinaryClosedPrincipalDivisor C dim a) :
    a.toMul.val ∈ Set.range (EtaleField.functionFieldConstants f) := by
  classical
  let (x : closedPoints C) := regular x
  have away : A.coeff o = 0 := by
    have hn := WeilDivisor.coeff_nonneg heff o
    by_contra h
    apply missing 0
    have bound := WeilDivisor.add_ofPoint_le_of_coeff_lt heff
      (x := o) (by rw [WeilDivisor.coeff_zero]; omega)
    simpa using bound
  have nonneg := WeilDivisor.coeff_nonneg ha o
  rw [WeilDivisor.coeff_add, ordinaryClosedPrincipalDivisor_coeff, away, zero_add] at nonneg
  obtain ⟨v,hv⟩ := (Scheme.exists_algebraMap_eq_iff_ord_nonneg (x := o.val) a.toMul.val).mpr nonneg
  obtain ⟨c,hc⟩ := curveStalkConstants_residue_surjective f o (IsLocalRing.residue _ v)
  by_contra nc
  let t := a.toMul.val - EtaleField.functionFieldConstants f c
  have nz : t ≠ 0 := sub_ne_zero.mpr fun e ↦ nc ⟨c,e.symm⟩
  have pos : 0 < C.ord t o.val := by
    dsimp only [t]
    rw [← curveStalkConstants_functionField f o.val c]
    apply (curveFibrePoint_iff o.val a.toMul.val (curveStalkConstants f o.val c)
      (fun e ↦ nc ⟨c,(e.trans (curveStalkConstants_functionField f o.val c)).symm⟩)).mpr
    refine ⟨v,hv,?_⟩
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]
    exact hc.symm
  let b : Additive C.functionFieldˣ := Additive.ofMul (Units.mk0 t nz)
  apply missing b
  apply WeilDivisor.le_iff.mpr
  intro x
  rw [WeilDivisor.coeff_add, ordinaryClosedPrincipalDivisor_coeff]
  change _ ≤ A.coeff x + C.ord t x.val
  rcases eq_or_ne x o with rfl | ne
  · rw [WeilDivisor.coeff_ofPoint_self, away, zero_add]
    omega
  rw [WeilDivisor.coeff_ofPoint_of_ne ne]
  have bound := WeilDivisor.coeff_nonneg ha x
  rw [WeilDivisor.coeff_add, ordinaryClosedPrincipalDivisor_coeff] at bound
  have hc0 : 0 ≤ C.ord (EtaleField.functionFieldConstants f c) x.val :=
    (Scheme.exists_algebraMap_eq_iff_ord_nonneg _).mp
      ⟨curveStalkConstants f x.val c,curveStalkConstants_functionField f x.val c⟩
  have lower := Scheme.ord_add (X := C) (x := x.val) (f := a.toMul.val)
    (g := -EtaleField.functionFieldConstants f c) (by simpa only [t,sub_eq_add_neg] using nz)
  rw [C.ord_neg, ← sub_eq_add_neg] at lower
  change min _ _ ≤ C.ord t x.val at lower
  have hx := WeilDivisor.coeff_nonneg heff x
  omega

section Proper
variable [IsProper f]

omit [LocallyOfFiniteType f] in
include regular in
/-- Given one effective translate at level `m`, the least level has a unique
effective representative. Its coefficient at the base point is zero. -/
theorem ordinaryDegreeZero_minimal_effectiveRepresentative
    (D : WeilDivisor (closedPoints C)) (hD : WeilDivisor.degree D = 0)
    (o : closedPoints C) (m : ℕ)
    (exists_m : ∃ b, 0 ≤ D + m • WeilDivisor.ofPoint o + ordinaryClosedPrincipalDivisor C dim b) :
    ∃ n ≤ m, ∃ (A : WeilDivisor (closedPoints C)) (a : Additive C.functionFieldˣ),
      A = D + n • WeilDivisor.ofPoint o + ordinaryClosedPrincipalDivisor C dim a ∧
      0 ≤ A ∧ WeilDivisor.degree A = n ∧ A.coeff o = 0 ∧
      (∀ i < n, ∀ b, ¬ 0 ≤ D + i • WeilDivisor.ofPoint o + ordinaryClosedPrincipalDivisor C dim b) ∧
      ∀ b, 0 ≤ A + ordinaryClosedPrincipalDivisor C dim b →
        b.toMul.val ∈ Set.range (EtaleField.functionFieldConstants f) := by
  classical
  let p := ordinaryClosedPrincipalDivisor C dim
  let T (i : ℕ) := D + i • WeilDivisor.ofPoint o
  let P (i : ℕ) := ∃ b, 0 ≤ T i + p b
  have ex : ∃ i, P i := ⟨m,exists_m⟩
  let n := Nat.find ex
  obtain ⟨a,ha⟩ := Nat.find_spec ex
  let A := T n + p a
  have lo (i : ℕ) (hi : i < n) : ¬ P i := Nat.find_min ex hi
  have deg (i : ℕ) (a : Additive C.functionFieldˣ) : WeilDivisor.degree (T i + p a) = i := by
    simp [T,p,hD,properCurve_principalDivisor_degree f dim regular]
  have missing (b) : ¬ WeilDivisor.ofPoint o ≤ A + p b := by
    intro h
    have eq : A + p b = T n + p (a + b) := by simp [A,map_add,add_assoc]
    rw [eq] at h
    cases e : n with
    | zero =>
      have bound := WeilDivisor.degree_nonneg (sub_nonneg.mpr h)
      rw [map_sub] at bound
      rw [WeilDivisor.degree_ofPoint, deg,e] at bound
      omega
    | succ i =>
      apply lo i (e ▸ Nat.lt_succ_self i)
      refine ⟨a+b,?_⟩
      rw [e] at h
      have es : T (i+1) + p (a+b) = T i + p (a+b) + WeilDivisor.ofPoint o := by
        dsimp only [T]
        rw [succ_nsmul]
        abel
      rw [es] at h
      exact (le_add_iff_nonneg_left _).mp h
  have away : A.coeff o = 0 := by
    have hn : 0 ≤ A.coeff o := WeilDivisor.coeff_nonneg ha o
    by_contra h
    apply missing 0
    have bound := WeilDivisor.add_ofPoint_le_of_coeff_lt ha
      (x := o) (by rw [WeilDivisor.coeff_zero]; change 0 < A.coeff o; omega)
    simpa using bound
  exact ⟨n,Nat.find_min' ex exists_m,A,a,rfl,ha,deg n a,away,
    fun i hi b hb ↦ lo i hi ⟨b,hb⟩,ordinarySection_constant_of_no_member_through f dim regular A o ha missing⟩

end Proper
end DimensionGrowth.EtaleCompactSections
