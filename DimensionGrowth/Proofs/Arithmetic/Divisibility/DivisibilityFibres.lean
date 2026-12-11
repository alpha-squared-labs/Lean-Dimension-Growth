/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Divisibility.DenominatorValues
public import DimensionGrowth.Proofs.Arithmetic.Heights.Specialization.SpecializationResultant
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicHeights
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum
import Mathlib.Algebra.Polynomial.Lifts

/-! On a nonexceptional parameter fibre, a nonzero value of the
denominator is an element-divisor of the integral Sylvester resultant. -/

public noncomputable section
open NumberField Module Polynomial
namespace DimensionGrowth

private theorem polynomialValue_count {k : Type} [Field k] (f : Polynomial k)
    (nonconstant : 0 < f.natDegree) (z : k) : CardBound {x | f.eval x = z} (f.natDegree:ℝ) := by
  classical
  let p := f-C z
  have nz : p ≠ 0 := by
    intro h
    have eq := sub_eq_zero.mp h
    simp [eq] at nonconstant
  have sub : {x | f.eval x = z} ⊆ (p.roots.toFinset : Set k) := by
    intro x hx
    change f.eval x = z at hx
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots nz).mpr (by simp [p,Polynomial.IsRoot,hx]))
  refine ⟨p.roots.toFinset.finite_toSet.subset sub, ?_⟩
  exact_mod_cast (Set.ncard_le_ncard sub p.roots.toFinset.finite_toSet).trans (by
    rw [Set.ncard_coe_finset]
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
      ((Polynomial.natDegree_sub_le ..).trans (by simp))))

/-- Bounded integral denominator values on a fibre with nonzero padded
resultant cost O(B^η), uniformly in both polynomials and the fibre.
Only integrality of g(x)/f(x) is needed. -/
theorem univariateDivisibilityFibre (K : Type) [Field K] [NumberField K] (d : ℕ)
    (A η : ℝ) (hA : 1 ≤ A) (hη : 0 < η) :
    ∃ C > (0:ℝ), ∀ B ≥ (2:ℝ), ∀ (f g : Polynomial K) (m n : ℕ),
      0 < f.natDegree → f.natDegree ≤ m → g.natDegree ≤ n → m ≤ d → n ≤ d →
      f.resultant g m n ≠ 0 →
      (∀ i, HouseBound (f.coeff i) (B^A)) → (∀ i, HouseBound (g.coeff i) (B^A)) →
      CardBound {x : K | IsIntegral ℤ x ∧ f.eval x ≠ 0 ∧ HouseBound (f.eval x) (B^A) ∧
        IsIntegral ℤ (g.eval x / f.eval x)} (C * B^η) := by
  classical
  let D := finrank ℚ K
  let ℓ := 2*d+1
  obtain ⟨E,hE,cap⟩ := constant_times_power_bound (ℓ.factorial:ℝ) (A*(ℓ:ℝ))
  let M := max E A
  have unit : 1 ≤ M := hA.trans (le_max_right ..)
  have mp := zero_lt_one.trans_le unit
  obtain ⟨c,hc,divisors⟩ := boundedElementDivisors D D (div_pos hη mp)
  refine ⟨c*(d+1:ℕ),by positivity,?_⟩
  intro B hB f g m n varies fd gd md nd nz cf cg
  have bp : 0 < B := by linarith
  have bo : 1 ≤ B := by linarith
  let T := B^M
  have big : 2 ≤ T := hB.trans (by simpa using Real.rpow_le_rpow_of_exponent_le bo unit)
  have ba : 1 ≤ B^A := Real.one_le_rpow bo (zero_le_one.trans hA)
  have bT : B^A ≤ T := Real.rpow_le_rpow_of_exponent_le bo (le_max_right ..)
  let ι := algebraMap (𝓞 K) K
  have lift (P : Polynomial K) (h : ∀ i, HouseBound (P.coeff i) (B^A)) :
      ∃ p : Polynomial (𝓞 K), p.map ι = P :=
    (Polynomial.mem_lifts ..).mp ((Polynomial.lifts_iff_coeff_lifts ..).mpr
      fun i ↦ ⟨⟨P.coeff i,(h i).1⟩,rfl⟩)
  obtain ⟨p,hp⟩ := lift f cf
  obtain ⟨q,hq⟩ := lift g cg
  let r := p.resultant q m n
  have eqR : ι r = f.resultant g m n := by rw [← hp, ← hq, Polynomial.resultant_map_map]
  have nr : r ≠ 0 := fun zero ↦ nz (eqR.symm.trans (zero ▸ ι.map_zero))
  have arch (v : InfinitePlace K) : v (r:K) ≤ T := by
    change v (ι r) ≤ T
    rw [eqR]
    have h := paddedResultant_abs_bound f g m n md nd v.val ba (fun i ↦ (cf i).2 v) (fun i ↦ (cg i).2 v)
    refine h.trans ((le_of_eq ?_).trans ((cap B hB).trans (Real.rpow_le_rpow_of_exponent_le bo (le_max_left ..))))
    rw [Real.rpow_mul bp.le, Real.rpow_natCast]
  have normBound := span_absNorm_le_of_house (le_refl D) r (by linarith : 1 ≤ T) arch
  have count := divisors K le_rfl r nr T big normBound
  have eqDeg (p : Polynomial (𝓞 K)) : (p.map ι).natDegree = p.natDegree :=
    Polynomial.natDegree_map_eq_of_injective RingOfIntegers.coe_injective _
  obtain ⟨u,v,_,_,bezout⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant p q
    ((eqDeg p).ge.trans (hp ▸ fd)) ((eqDeg q).ge.trans (hq ▸ gd)) (Or.inl (by omega : m ≠ 0))
  let S := {x : K | IsIntegral ℤ x ∧ f.eval x ≠ 0 ∧ HouseBound (f.eval x) (B^A) ∧
        IsIntegral ℤ (g.eval x / f.eval x)}
  let Z := {z : 𝓞 K | z ∣ r ∧ ∀ w : InfinitePlace K, w (z:K) ≤ T}
  have cover (x : K) (hx : x ∈ S) : ∃ z : Z, f.eval x = (z.val:K) := by
    let a : 𝓞 K := ⟨x,hx.1⟩
    let t : 𝓞 K := ⟨g.eval x / f.eval x,hx.2.2.2⟩
    have pf : ι (p.eval a) = f.eval x := by rw [← Polynomial.eval_map_apply, hp]; rfl
    have qg : ι (q.eval a) = g.eval x := by rw [← Polynomial.eval_map_apply, hq]; rfl
    have mult : q.eval a = p.eval a * t := by
      apply RingOfIntegers.coe_injective (K := K)
      change ι (q.eval a) = ι (p.eval a * t)
      rw [map_mul, pf, qg]
      exact (mul_div_cancel₀ _ hx.2.1).symm
    have val := congrArg (Polynomial.eval a) bezout
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at val
    have dvd : p.eval a ∣ r := ⟨u.eval a + t*v.eval a, by dsimp only [r]; rw [← val, mult]; ring⟩
    refine ⟨⟨p.eval a,dvd,fun w ↦ ?_⟩,pf.symm⟩
    change w (ι (p.eval a)) ≤ T
    rw [pf]
    exact ((hx.2.2.1).2 w).trans bT
  have bound := cardBound_of_set_cover count S (fun z ↦ {x | f.eval x = (z.val:K)}) cover
    (Nat.cast_nonneg f.natDegree) (fun z ↦ polynomialValue_count f varies _)
  refine bound.weaken ?_
  have power : T^(η/M) = B^η := by
    rw [show T = B^M from rfl, ← Real.rpow_mul bp.le]
    congr 1
    field_simp
  rw [power,mul_right_comm c]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast fd.trans (md.trans (Nat.le_succ d))) hc.le)
    (Real.rpow_nonneg bp.le _)

end DimensionGrowth
