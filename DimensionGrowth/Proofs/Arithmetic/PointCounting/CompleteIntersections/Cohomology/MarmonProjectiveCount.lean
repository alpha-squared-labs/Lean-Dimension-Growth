/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.CompleteIntersections.Geometry.MarmonHomogenization
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Algebra.GroupWithZero.Units.Fintype

/-! Recover the affine estimate of Marmon, Acta Arith. 141 (2010), Prop. 3.2,
from the projective estimate in Katz's appendix to Hooley, Theorem 1.
The two projective counts use the same ground field as the affine chart. -/

@[expose] public noncomputable section
open MvPolynomial Projectivization
namespace DimensionGrowth.Marmon

variable {k : Type} [Field k] {n r : ℕ}

def projectiveLocus (fs : Fin r → Poly k n) : Set (Point k n) := {p | p.rep ∈ locus fs}

theorem projectiveLocus_mk_iff {fs : Fin r → Poly k n} {d : Fin r → ℕ}
    (hom : ∀ i, (fs i).IsHomogeneous (d i)) {x : Vec k n} (hx : x ≠ 0) :
    mk k x hx ∈ projectiveLocus fs ↔ x ∈ locus fs := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep k x hx
  change (∀ i, eval _ (fs i) = 0) ↔ _
  rw [← ha]
  simp only [Units.smul_def, IsHomogeneous.eval_smul (hom _), mul_eq_zero,
    pow_ne_zero _ a.ne_zero, false_or, locus, Set.mem_ofPred_eq]

/-- The projective closure is the disjoint sum of the original affine
solutions and the projective solutions of the leading forms. -/
theorem projective_chart_count [Fintype k] (fs : Fin r → Poly k n) :
    (projectiveLocus (closureForms fs)).ncard =
      (locus fs).ncard + (projectiveLocus (leadingForms fs)).ncard := by
  classical
  let V := projectiveLocus (closureForms fs)
  let Z := projectiveLocus (leadingForms fs)
  have hom (i) := homogenized_homogeneous (fs i) (fs i).totalDegree
  have homTop (i) := homogeneousComponent_mem (fs i).totalDegree (fs i)
  have nz (x : Vec k n) : (Fin.cons (1 : k) x : Vec k (n+1)) ≠ 0 :=
    fun eq ↦ (one_ne_zero : (1 : k) ≠ 0) (by simpa using congrFun eq 0)
  have nz₀ (p : Point k n) : (Fin.cons (0 : k) p.rep : Vec k (n+1)) ≠ 0 :=
    fun eq ↦ p.rep_ne_zero (funext fun i ↦ by simpa using congrFun eq i.succ)
  let a (x : locus fs) : V := ⟨mk k (Fin.cons 1 x.val) (nz x.val),
    (projectiveLocus_mk_iff (fs := closureForms fs) hom _).mpr ((closureForms_one fs _).mpr x.property)⟩
  let z (p : Z) : V := ⟨mk k (Fin.cons 0 p.val.rep) (nz₀ p.val),
    (projectiveLocus_mk_iff (fs := closureForms fs) hom _).mpr ((closureForms_zero fs _).mpr p.property)⟩
  have injA : Function.Injective a := by
    intro x y same
    obtain ⟨t, eq⟩ := (mk_eq_mk_iff' k ..).mp (congrArg Subtype.val same)
    have one : t = 1 := by simpa [Pi.smul_apply] using congrFun eq 0
    subst t
    exact Subtype.ext (funext fun i ↦ by simpa using (congrFun eq i.succ).symm)
  have injZ : Function.Injective z := by
    intro x y same
    obtain ⟨t, eq⟩ := (mk_eq_mk_iff' k ..).mp (congrArg Subtype.val same)
    apply Subtype.ext
    rw [← x.val.mk_rep, ← y.val.mk_rep]
    exact (mk_eq_mk_iff' k ..).mpr ⟨t, funext fun i ↦ by simpa [Pi.smul_apply] using congrFun eq i.succ⟩
  have disjoint (x : locus fs) (p : Z) : a x ≠ z p := by
    intro same
    obtain ⟨t, eq⟩ := (mk_eq_mk_iff' k ..).mp (congrArg Subtype.val same)
    simpa [Pi.smul_apply] using congrFun eq 0
  have onto : Function.Surjective (Sum.elim a z) := by
    intro ⟨p, hp⟩
    by_cases head : p.rep 0 = 0
    · let x := Fin.tail p.rep
      have reconstruct : Fin.cons (0 : k) x = p.rep := by rw [← head]; exact Fin.cons_self_tail _
      have nx : x ≠ 0 := by
        intro zero
        apply p.rep_ne_zero
        rw [← reconstruct, zero]
        exact funext (Fin.cases rfl (fun _ ↦ rfl))
      let q := mk k x nx
      have hq : q ∈ Z := (projectiveLocus_mk_iff (fs := leadingForms fs) homTop _).mpr
        ((closureForms_zero fs x).mp (reconstruct.symm ▸ hp))
      refine ⟨Sum.inr ⟨q, hq⟩, Subtype.ext ?_⟩
      change mk k (Fin.cons 0 q.rep) _ = p
      rw [← p.mk_rep]
      obtain ⟨t, eq⟩ := exists_smul_eq_mk_rep k x nx
      apply (mk_eq_mk_iff' k ..).mpr
      refine ⟨(t : k), funext (Fin.cases (by simp [head]) (fun i ↦ ?_))⟩
      exact congrFun eq i
    · let t := (p.rep 0)⁻¹
      let w := t • p.rep
      have one : w 0 = 1 := inv_mul_cancel₀ head
      have reconstruct : Fin.cons (1 : k) (Fin.tail w) = w := by rw [← one]; exact Fin.cons_self_tail _
      have ha : Fin.tail w ∈ locus fs := by
        apply (closureForms_one fs _).mp
        rw [reconstruct]
        intro i
        exact ((hom i).eval_smul t p.rep).trans (mul_eq_zero.mpr (Or.inr (hp i)))
      refine ⟨Sum.inl ⟨_, ha⟩, Subtype.ext ?_⟩
      change mk k (Fin.cons 1 (Fin.tail w)) _ = p
      rw [← p.mk_rep]
      exact (mk_eq_mk_iff' k ..).mpr ⟨t, reconstruct.symm⟩
  have inj : Function.Injective (Sum.elim a z) := by
    rintro (x|p) (y|q) h
    · exact congrArg Sum.inl (injA h)
    · exact (disjoint _ _ h).elim
    · exact (disjoint _ _ h.symm).elim
    · exact congrArg Sum.inr (injZ h)
  exact (Nat.card_congr (Equiv.ofBijective _ ⟨inj, onto⟩)).symm.trans (Nat.card_sum ..)

/-- Each nonzero point of a homogeneous cone is a unique unit multiple
of the chosen representative of its projective point. -/
def projectiveConeNonzeroEquiv (fs : Fin r → Poly k n) (ds : Fin r → ℕ)
    (hom : ∀ i, (fs i).IsHomogeneous (ds i)) :
    projectiveLocus fs × kˣ ≃ ↥(locus fs \ {0}) := by
  let mul (w : projectiveLocus fs × kˣ) : ↥(locus fs \ {0}) :=
    ⟨w.2 • w.1.val.rep, fun i ↦ ((hom i).eval_smul (w.2 : k) _).trans
      (mul_eq_zero.mpr (Or.inr (w.1.property i))), (by change (w.2 : k) • w.1.val.rep ≠ 0; exact smul_ne_zero w.2.ne_zero w.1.val.rep_ne_zero)⟩
  apply Equiv.ofBijective mul
  constructor
  · rintro ⟨p,u⟩ ⟨q,v⟩ eq
    have sm : u • p.val.rep = v • q.val.rep := congrArg Subtype.val eq
    have pq : p = q := by
      apply Subtype.ext
      rw [← p.val.mk_rep, ← q.val.mk_rep]
      exact (mk_eq_mk_iff k ..).mpr ⟨u⁻¹*v, by rw [mul_smul, ← sm, inv_smul_smul]⟩
    subst q
    exact Prod.ext rfl (Units.ext (smul_left_injective k p.val.rep_ne_zero sm))
  · rintro ⟨x,hx,nz⟩
    let p := mk k x nz
    obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep k x nz
    refine ⟨(⟨p, (projectiveLocus_mk_iff hom nz).mpr hx⟩, a⁻¹), Subtype.ext ?_⟩
    change a⁻¹ • (mk k x nz).rep = x
    rw [← ha, inv_smul_smul]

/-- The vertex and the nonzero scalar multiples account for every
rational point of the cone over the original finite field. -/
theorem homogeneousCone_count [Fintype k] (fs : Fin r → Poly k n) (ds : Fin r → ℕ)
    (hom : ∀ i, (fs i).IsHomogeneous (ds i)) (origin : 0 ∈ locus fs) :
    (locus fs).ncard = (projectiveLocus fs).ncard * (Fintype.card k - 1) + 1 := by
  classical
  have count := Nat.card_congr (projectiveConeNonzeroEquiv fs ds hom)
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := kˣ), Fintype.card_units] at count
  simp only [Nat.card_coe_set_eq] at count
  rw [count, Set.ncard_sdiff_singleton_add_one origin]

/-- All nonzero multiples of a projective representative are distinct
affine solutions. This upper bound does not require smoothness. -/
theorem projectiveLocus_upper (n r b : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (k : Type) [Field k] [Fintype k] (fs : Fin r → Poly k n)
    (ds : Fin r → ℕ) (d : ℕ), (∀ i, ds i ≤ b ∧ (fs i).IsHomogeneous (ds i)) →
    dimAtMost (locus (fun i ↦ geometric (fs i))) (d+1 : ℕ) →
    ((projectiveLocus fs).ncard : ℝ) ≤ C * residueSize k^d := by
  classical
  obtain ⟨c, hc, count⟩ := equationCount n r b
  refine ⟨2*c, by positivity, ?_⟩
  intro k _ _ fs ds d degrees dim
  let e := projectiveConeNonzeroEquiv fs ds (fun i ↦ (degrees i).2)
  have bound := (Nat.card_congr e).le.trans
    (Nat.card_le_card_of_injective (Set.inclusion (Set.sdiff_subset (s := locus fs) (t := {0})))
      (Set.inclusion_injective _))
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := kˣ), Fintype.card_units] at bound
  have qtwo : 2 ≤ Fintype.card k := Fintype.one_lt_card
  have points : ((projectiveLocus fs).ncard : ℝ) * (residueSize k-1) ≤ (locus fs).ncard := by
    change ((projectiveLocus fs).ncard : ℝ) * ((Fintype.card k : ℝ)-1) ≤ (locus fs).ncard
    have sub : ((Fintype.card k-1 : ℕ) : ℝ) = (Fintype.card k : ℝ)-1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [← sub]
    simp only [Nat.card_coe_set_eq] at bound
    exact_mod_cast bound
  have upper := points.trans (count k fs (d+1) (fun i ↦ (degrees i).2.totalDegree_le.trans (degrees i).1) dim)
  have two : 2 ≤ residueSize k := by
    change (2 : ℝ) ≤ (Fintype.card k : ℝ)
    exact_mod_cast qtwo
  apply le_of_mul_le_mul_right ?_ (by linarith : 0 < residueSize k)
  rw [pow_succ] at upper
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (projectiveLocus fs).ncard) (sub_nonneg.mpr two)]

/-- Hooley–Katz, Appendix, Theorem 1, in cone coordinates. With `t`
bounding the dimension of the singular cone, the projective singular locus
has dimension at most `t-1`, including the smooth case `t=0`. -/
def ProjectiveEstimate : Prop :=
  ∀ n r b : ℕ, r < n → ∃ C ≥ (0 : ℝ), ∀ (k : Type) [Field k] [Fintype k],
    Fintype.card k = ringChar k → ∀ (fs : Fin r → Poly k n) (ds : Fin r → ℕ),
    (∀ i, 1 ≤ ds i ∧ ds i ≤ b ∧ (fs i).IsHomogeneous (ds i)) →
    affineDim (locus (fun i ↦ geometric (fs i))) = ↑(n-r) →
    ∀ t : ℕ, dimAtMost (singularCI (fun i ↦ geometric (fs i))) t →
    |((projectiveLocus fs).ncard : ℝ) - ∑ j ∈ Finset.range (n-r), residueSize k^j| ≤
      C * residueSize k^(((n : ℝ)-r-1+t)/2)

/-- The dimension tested by Hooley's reduction is the dimension of the
smooth section after cutting by the bound on the singular cone. -/
def ProjectiveEstimateIn (fields : ℕ → ℕ → Prop) (dimensions : ℕ → Prop) : Prop :=
  ∀ n r b : ℕ, r < n → ∃ C ≥ (0 : ℝ), ∀ (k : Type) [Field k] [Fintype k],
    fields (Fintype.card k) (ringChar k) → ∀ (fs : Fin r → Poly k n) (ds : Fin r → ℕ),
    (∀ i, 1 ≤ ds i ∧ ds i ≤ b ∧ (fs i).IsHomogeneous (ds i)) →
    affineDim (locus (fun i ↦ geometric (fs i))) = ↑(n-r) →
    ∀ t : ℕ, dimensions (n-r-1-t) → dimAtMost (singularCI (fun i ↦ geometric (fs i))) t →
    |((projectiveLocus fs).ncard : ℝ) - ∑ j ∈ Finset.range (n-r), residueSize k^j| ≤
      C * residueSize k^(((n : ℝ)-r-1+t)/2)

/-- The affine closure and its section at infinity have the same list of
specified homogeneous degrees, even when some equations are linear. -/
theorem affineEstimate_of_projectiveDegrees {fields : ℕ → ℕ → Prop} {dimensions : ℕ → Prop}
    (allowed : ∀ {r : ℕ}, (Fin r → ℕ) → Prop)
    (projective : ∀ n r b : ℕ, r < n → ∃ C ≥ (0 : ℝ), ∀ (k : Type) [Field k] [Fintype k],
      fields (Fintype.card k) (ringChar k) → ∀ (fs : Fin r → Poly k n) (ds : Fin r → ℕ), allowed ds →
      (∀ i, 1 ≤ ds i ∧ ds i ≤ b ∧ (fs i).IsHomogeneous (ds i)) →
      affineDim (locus (fun i ↦ geometric (fs i))) = ↑(n-r) →
      ∀ t : ℕ, dimensions (n-r-1-t) → dimAtMost (singularCI (fun i ↦ geometric (fs i))) t →
      |((projectiveLocus fs).ncard : ℝ) - ∑ j ∈ Finset.range (n-r), residueSize k^j| ≤
        C * residueSize k^(((n : ℝ)-r-1+t)/2)) :
    ∀ n r b : ℕ, r < n → ∃ C : ℝ, ∀ (k : Type) [Field k] [Fintype k],
      fields (Fintype.card k) (ringChar k) → ∀ (fs : Fin r → Poly k n) (s : ℤ),
      allowed (fun i ↦ (fs i).totalDegree) →
      (∀ i, 1 ≤ (fs i).totalDegree ∧ (fs i).totalDegree ≤ b) →
      affineDim (locus (fun i ↦ atInfinity (fs i))) = ↑(n-r) →
      dimAtMost (singularCI (fun i ↦ atInfinity (fs i))) (s+1) → -1 ≤ s →
      dimensions (n-r-(s+2).toNat) →
      |((locus fs).ncard : ℝ) - residueSize k^(n-r)| ≤ C*residueSize k^(((n:ℝ)-r+2+s)/2) := by
  intro n r b hr
  obtain ⟨C, hC, closure⟩ := projective (n+1) r b (by omega)
  obtain ⟨D, hD, boundary⟩ := projective n r b hr
  refine ⟨C+D, ?_⟩
  intro k _ _ prime fs s admissible deg hd sing hs range
  let gs := fun i ↦ geometric (fs i)
  let t := (s+1).toNat
  have tval : (t : ℤ) = s+1 := Int.toNat_of_nonneg (by omega)
  have tvalR : (t : ℝ) = s+1 := by exact_mod_cast tval
  have next : (s+2).toNat = t+1 := by omega
  have topdim : affineDim (locus (leadingForms gs)) = ↑(n-r) := leadingForms_map fs ▸ hd
  have topsing : dimAtMost (singularCI (leadingForms gs)) t := by
    rw [tval, ← leadingForms_map]; exact sing
  have gd (i) : (gs i).totalDegree = (fs i).totalDegree := by
    simp only [gs, geometric, totalDegree, support_map_of_injective _ (algebraMap k (Alg k)).injective]
  have gp (i) : 1 ≤ (gs i).totalDegree := (gd i).symm ▸ (deg i).1
  have Y := closure k prime (closureForms fs) (fun i ↦ (fs i).totalDegree) admissible
    (fun i ↦ ⟨(deg i).1, (deg i).2, homogenized_homogeneous ..⟩)
    (closureForms_map fs ▸ closure_expected_dimension gs hr gp topdim) (t+1)
    (by simpa only [show n+1-r-1-(t+1) = n-r-(s+2).toNat by omega] using range)
    (closureForms_map fs ▸ closure_singular_dimension gs gp topsing)
  have Z := boundary k prime (leadingForms fs) (fun i ↦ (fs i).totalDegree) admissible
    (fun i ↦ ⟨(deg i).1, (deg i).2, homogeneousComponent_mem ..⟩) hd t
    (by simpa only [show n-r-1-t = n-r-(s+2).toNat by omega] using range) (tval ▸ sing)
  let q := residueSize k
  let A := ((n : ℝ)-r+2+s)/2
  have qone : 1 ≤ q := by
    change (1 : ℝ) ≤ (Fintype.card k : ℝ)
    exact_mod_cast Nat.one_le_of_lt (Fintype.card_pos (α := k))
  have exY : (((n+1 : ℕ) : ℝ)-r-1+(t+1 : ℕ))/2 = A := by
    push_cast; dsimp only [A]; linarith
  have exZ : ((n : ℝ)-r-1+t)/2 ≤ A := by dsimp only [A]; linarith
  rw [exY, show n+1-r = n-r+1 by omega, Finset.sum_range_succ, projective_chart_count,
    Nat.cast_add] at Y
  change |((locus fs).ncard : ℝ) - q^(n-r)| ≤ (C+D)*q^A
  let z := ((projectiveLocus (leadingForms fs)).ncard : ℝ) - ∑ j ∈ Finset.range (n-r), q^j
  have hZ : |z| ≤ D*q^A := Z.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le qone exZ) hD)
  have hY : |((locus fs).ncard : ℝ) - q^(n-r) + z| ≤ C*q^A := by
    convert Y using 2
    dsimp [z, q]
    ring
  simpa only [add_sub_cancel_right, add_mul] using
    (abs_sub (((locus fs).ncard : ℝ) - q^(n-r) + z) z).trans (add_le_add hY hZ)

/-- The closure and its section at infinity use the same smooth-section
dimension, so the subtraction also works in a restricted dimension range. -/
theorem affineEstimate_of_projectiveIn {fields : ℕ → ℕ → Prop} {dimensions : ℕ → Prop}
    (projective : ProjectiveEstimateIn fields dimensions) :
    ∀ n r b : ℕ, r < n → ∃ C : ℝ, ∀ (k : Type) [Field k] [Fintype k],
      fields (Fintype.card k) (ringChar k) → ∀ (fs : Fin r → Poly k n) (s : ℤ),
      (∀ i, 1 ≤ (fs i).totalDegree ∧ (fs i).totalDegree ≤ b) →
      affineDim (locus (fun i ↦ atInfinity (fs i))) = ↑(n-r) →
      dimAtMost (singularCI (fun i ↦ atInfinity (fs i))) (s+1) → -1 ≤ s →
      dimensions (n-r-(s+2).toNat) →
      |((locus fs).ncard : ℝ) - residueSize k^(n-r)| ≤ C*residueSize k^(((n:ℝ)-r+2+s)/2) := by
  have h := affineEstimate_of_projectiveDegrees (fields := fields) (dimensions := dimensions) (fun _ ↦ True)
    (fun n r b hr ↦ by
      obtain ⟨C,hC,est⟩ := projective n r b hr
      exact ⟨C,hC,fun k _ _ ok fs ds _ ↦ est k ok fs ds⟩)
  intro n r b hr
  obtain ⟨C,est⟩ := h n r b hr
  exact ⟨C,fun k _ _ ok fs s ↦ est k ok fs s trivial⟩

/-- Subtract the two projective estimates. Their geometric series differ
by exactly the affine main term, even for curves and smooth infinity. -/
theorem affineCompleteIntersection_of_projective (projective : ProjectiveEstimate) :
    Claim.affineCompleteIntersection := by
  have gates : ProjectiveEstimateIn (· = ·) (fun _ ↦ True) := by
    intro n r b hr
    obtain ⟨C,hC,h⟩ := projective n r b hr
    exact ⟨C,hC,fun k _ _ p fs ds deg dim t _ ↦ h k p fs ds deg dim t⟩
  intro n r b hr
  obtain ⟨C,h⟩ := affineEstimate_of_projectiveIn gates n r b hr
  exact ⟨C, fun k _ _ p fs s deg dim sing hs ↦ h k p fs s deg dim sing hs trivial⟩

end DimensionGrowth.Marmon
