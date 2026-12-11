/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.ProjectiveCoverResidueCount

/-! The order of the original homogeneous minor ideal at each sufficiently
large good prime. The finite-field point-count input is uniform in the form. -/

@[expose] public noncomputable section
open MvPolynomial
open scoped Classical BigOperators
namespace DimensionGrowth

private theorem residueWeight_invRoot {q c D : ℝ} {n W : ℕ} (dim : 0 < n) (weight : 0 < W)
    (qp : 0 < q) (cp : 0 ≤ c) (dp : 0 ≤ D)
    (small : (W:ℝ) ≤ q^n+c*(q^n/Real.sqrt q)) :
    D^((n:ℝ)⁻¹)/q*(1-c/Real.sqrt q) ≤ (D/W)^((n:ℝ)⁻¹) := by
  let r := (n:ℝ)⁻¹
  let a := c/Real.sqrt q
  have sp := Real.sqrt_pos.mpr qp
  have ap : 0 ≤ a := div_nonneg cp sp.le
  have one : 0 < 1+a := by linarith
  have rp : 0 ≤ r := inv_nonneg.mpr (Nat.cast_nonneg n)
  have wp : 0 < (W:ℝ) := by exact_mod_cast weight
  have rone : r ≤ 1 := (inv_le_one₀ (Nat.cast_pos.mpr dim)).mpr (by exact_mod_cast dim)
  have mass : (W:ℝ) ≤ q^n*(1+a) := by
    convert small using 1
    dsimp only [a]
    ring
  have power : (W:ℝ)^r ≤ q*(1+a) := calc
    _ ≤ (q^n*(1+a))^r := Real.rpow_le_rpow wp.le mass rp
    _ = q*(1+a)^r := by rw [Real.mul_rpow (pow_nonneg qp.le _) one.le,Real.pow_rpow_inv_natCast qp.le dim.ne']
    _ ≤ q*(1+a) := mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le
      (by linarith : 1 ≤ 1+a) rone).trans_eq (Real.rpow_one _)) qp.le
  have factor : 1-a ≤ 1/(1+a) := (le_div_iff₀ one).mpr (by nlinarith [sq_nonneg a])
  calc
    _ ≤ D^r/q*(1/(1+a)) := mul_le_mul_of_nonneg_left factor (div_nonneg (Real.rpow_nonneg dp _) qp.le)
    _ = D^r/(q*(1+a)) := by field_simp
    _ ≤ D^r/(W:ℝ)^r := div_le_div_of_nonneg_left (Real.rpow_nonneg dp _) (Real.rpow_pos_of_pos wp _) power
    _ = _ := (Real.div_rpow dp wp.le r).symm

def projectiveMinorOrderEstimate (n δ : ℕ) : Prop :=
  ∃ C q₀ : ℝ, 0 ≤ C ∧ 1 ≤ q₀ ∧
      ∀ (R k : Type) [CommRing R] [IsDedekindDomain R] [Field k] [Fintype k]
        (red : R →+* k), Function.Surjective red → RingHom.ker red ≠ ⊥ →
      δ < ringChar k → q₀ ≤ Fintype.card k → ∀ (F : Poly R (n+2)), F.IsHomogeneous δ →
      Irreducible (geometric (MvPolynomial.map red F)) →
      ∀ (m t : ℕ) (x : Fin m → Vec R (n+2)), (∀ i, eval (x i) F = 0) → (∀ i, red ∘ x i ≠ 0) →
      let q := residueSize k
      ∃ v : ℕ, rowMinorIdeal (projectiveChartEvaluation x t) ≤ (RingHom.ker red)^v ∧
        (n:ℝ)/(n+1)*m*(((n.factorial:ℝ)*m)^((n:ℝ)⁻¹)/q)*(1-C/Real.sqrt q)-(n+1)*m ≤ v

/-- At a good prime all original rows are retained. The local lower bound
has leading term n/(n+1)·m·(n!m)^(1/n)/q, a uniform relative error
O(q^(-1/2)), and an explicit error (n+1)m. -/
theorem projectiveGoodPrime_minorOrderOfGoodCone (n δ : ℕ) (dim : 0 < n) (degree : 2 ≤ δ)
    (ff : finiteFieldGoodConeCountAt (n+1) δ) : projectiveMinorOrderEstimate n δ := by
  obtain ⟨C,q₀,cp,qone,all⟩ := projectiveResidue_weightedCountOfGoodCone n δ degree ff
  refine ⟨C,q₀,cp,qone,?_⟩
  intro R k _ _ _ _ red surj np large size F hom irr m t x on primitive q
  by_cases present : 0 < m
  swap
  · obtain rfl : m = 0 := by omega
    exact ⟨0,by simp,by simp⟩
  let H := MvPolynomial.map red F
  have geo : geoForm δ H := ⟨hom.map _,irr⟩
  have nh : H ≠ 0 := fun z ↦ irr.ne_zero (by change geometric H = 0; simp [z,geometric])
  let tag (i) : Point k (n+2) := Projectivization.mk k (red ∘ x i) (primitive i)
  let S := Finset.univ.image tag
  let label (i : Fin m) : S := ⟨tag i,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have rep (i) : ∃ s : k, s ≠ 0 ∧ red ∘ x i = s • (tag i).rep := by
    obtain ⟨s,eq⟩ := (Projectivization.mk_eq_mk_iff k _ _ (primitive i) (tag i).rep_ne_zero).mp (tag i).mk_rep.symm
    exact ⟨s,s.ne_zero,eq.symm⟩
  have points (p) (hp : p ∈ S) : eval p.rep H = 0 := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨s,ns,rel⟩ := rep i
    have z := congrArg red (on i)
    rw [map_eval,rel,geo.1.eval_smul,map_zero] at z
    exact (mul_eq_zero.mp z).resolve_left (pow_ne_zero _ ns)
  let bad (p : Point k (n+2)) := p.rep ∈ singularCone H
  let w (a : S) := if bad a.val then δ else 1
  let W := ∑ a, w a
  have bud (a : S) : w a = δ ∨ (w a = 1 ∧ ∃ l, eval a.val.rep (pderiv l H) ≠ 0) := by
    by_cases h : bad a.val
    · exact Or.inl (ite_eq_left h)
    · refine Or.inr ⟨ite_eq_right h,?_⟩
      by_contra! vanish
      exact h ⟨points a.val a.property,vanish⟩
  have posW : 0 < W := by
    let o : Fin m := ⟨0,present⟩
    have pos : 0 < w (label o) := by dsimp only [w]; split <;> omega
    exact pos.trans_le (Finset.single_le_sum (f := w) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _))
  have weighted : W ≤ S.card+(S.filter bad).card*δ := by
    calc
      W = ∑ p ∈ S, (if bad p then δ else 1) := Finset.sum_coe_sort S (fun p ↦ if bad p then δ else 1)
      _ ≤ ∑ p ∈ S, (1+if bad p then δ else 0) := Finset.sum_le_sum fun p _ ↦ by split <;> omega
      _ = _ := by rw [Finset.sum_add_distrib,←Finset.sum_filter]; simp
  have weightR : (W:ℝ) ≤ q^n+C*(q^n/Real.sqrt q) := by
    have le := (Nat.cast_le (α:=ℝ)).mpr weighted
    rw [Nat.cast_add,Nat.cast_mul,mul_comm _ (δ:ℝ)] at le
    exact le.trans (all k large size H geo S points)
  obtain ⟨v,order,lower⟩ := projectiveMixedResidues_order dim red surj np F hom (by omega) nh large x on
    Subtype.val w bud posW label rep t
  refine ⟨v,order,le_trans ?_ lower⟩
  have qp : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have dr := residueWeight_invRoot (D:=(n.factorial:ℝ)*m) dim posW qp cp (by positivity) weightR
  have factor : 0 ≤ (n:ℝ)/(n+1)*m := by positivity
  have mul := mul_le_mul_of_nonneg_left dr factor
  linarith only [mul]

theorem projectiveGoodPrime_minorOrderOfCone (n δ : ℕ) (dim : 0 < n) (degree : 2 ≤ δ)
    (ff : finiteFieldConeCountAt (n+1) δ) : projectiveMinorOrderEstimate n δ :=
  projectiveGoodPrime_minorOrderOfGoodCone n δ dim degree (finiteFieldGoodConeCount_of_all ff)

theorem projectiveGoodPrime_minorOrderAt (n δ : ℕ) (dim : 0 < n) (degree : 2 ≤ δ)
    (ff : finiteFieldHypersurfaceCountAt (n+1) δ) : projectiveMinorOrderEstimate n δ :=
  projectiveGoodPrime_minorOrderOfCone n δ dim degree (finiteFieldConeCount_of_affine ff)

theorem projectiveGoodPrime_minorOrder (ff : Claim.finiteFieldHypersurfaceCount)
    (n δ : ℕ) (dim : 0 < n) (degree : 2 ≤ δ) : projectiveMinorOrderEstimate n δ :=
  projectiveGoodPrime_minorOrderAt n δ dim degree (ff (n+1) δ (by omega) degree)

end DimensionGrowth
