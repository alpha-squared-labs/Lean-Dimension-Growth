/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.EllipticCurves.EllipticQuadraticPointCount
public import DimensionGrowth.Proofs.ExponentialSums.KloostermanSums.KloostermanWeilBound
import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.StepanovSquareCovers
import DimensionGrowth.Proofs.AlgebraicGeometry.Curves.EllipticCurves.WeierstrassSingularTrace
import Mathlib.Tactic.ComputeDegree

/-! Hasse's bound in odd characteristic. A coarse Stepanov bound for both
quadratic twists is uniform over all finite fields. The quadratic-extension
point group bounds the square of the normalized trace by two plus the
trace over the extension, so the supremum is at most two. -/

public noncomputable section
open Polynomial WeierstrassCurve
open scoped Classical
namespace DimensionGrowth.EllipticQuadraticPointCount
variable {k : Type} [Field k] [Fintype k]

private theorem affineSum (a b c γ : k) :
    (Nat.card (affinePoints a b c γ) : ℂ) = ∑ x : k, ∑ y : k, if γ*y^2 = rhs a b c x then 1 else 0 := by
  let p (z : k × k) := γ*z.2^2 = rhs a b c z.1
  change (Nat.card {z : k × k // p z} : ℂ) = _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_boole, Fintype.sum_prod_type]

private theorem twists_add (odd : ringChar k ≠ 2) (τ : k) (ns : ¬ IsSquare τ) (a b c : k) :
    Nat.card (affinePoints a b c τ) + Nat.card (affinePoints a b c 1) = 2 * Fintype.card k := by
  have fibre (x : k) :
      (∑ y : k, if τ*y^2 = rhs a b c x then (1:ℂ) else 0) +
        (∑ y : k, if y^2 = rhs a b c x then (1:ℂ) else 0) = 2 := by
    simpa using squareAndNonsquare_sum odd τ ns (fun v ↦ if v = rhs a b c x then 1 else 0)
  have total : (Nat.card (affinePoints a b c τ):ℂ) + Nat.card (affinePoints a b c 1) = 2*(Fintype.card k:ℂ) := by
    rw [affineSum,affineSum]
    simp only [one_mul, ← Finset.sum_add_distrib, fibre]
    simp [mul_comm]
  exact_mod_cast total

private theorem affine_weak {γ : k} (nonzero : γ ≠ 0) (odd : ringChar k ≠ 2)
    (large : 100 ≤ Nat.card k) (a b c : k) :
    (Nat.card (affinePoints a b c γ) : ℝ) ≤ residueSize k + 1210 * Real.sqrt (residueSize k) := by
  let f := C γ⁻¹*(X^3 + C a*X^2 + C b*X + C c)
  have monicDegree : (X^3 + C a*X^2 + C b*X + C c).natDegree = 3 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero (by compute_degree)
    have coef : (X^3 + C a*X^2 + C b*X + C c).coeff 3 = 1 := by compute_degree!
    rw [coef]
    exact one_ne_zero
  have degree : f.natDegree = 3 := (natDegree_C_mul (inv_ne_zero nonzero)).trans monicDegree
  have nonsquare (v : k) (g : k[X]) : f ≠ C v*g^2 := by
    rintro eq
    by_cases z : v = 0
    · simp [eq,z] at degree
    · rw [eq,natDegree_C_mul z,natDegree_pow] at degree
      omega
  have parity := FiniteField.odd_card_of_char_ne_two odd
  have even : 2 ∣ Nat.card k - 1 := by rw [Nat.card_eq_fintype_card]; omega
  have cap := stepanovSquareCover_card f 3 degree even nonsquare large
  have read (z : k × k) : z.2^2 = f.eval z.1 ↔ γ*z.2^2 = rhs a b c z.1 := by
    simp only [f, eval_add, eval_mul, eval_pow, eval_X, eval_C, rhs]
    exact eq_inv_mul_iff_mul_eq₀ nonzero
  simp_rw [read] at cap
  have card : (Finset.univ.filter fun z : k × k ↦ γ*z.2^2 = rhs a b c z.1).card =
      Nat.card (affinePoints a b c γ) := by
    symm
    change Nat.card {z : k × k // γ*z.2^2 = rhs a b c z.1} = _
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [card] at cap
  change Nat.card (affinePoints a b c γ) ≤ Nat.card k + 1210*(Nat.card k).sqrt at cap
  have bound : (Nat.card (affinePoints a b c γ):ℝ) ≤ Nat.card k + 1210*((Nat.card k).sqrt:ℝ) := by exact_mod_cast cap
  rw [show residueSize k = (Nat.card k : ℝ) by simp [residueSize]]
  exact bound.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left Real.nat_sqrt_le_real_sqrt (by norm_num)))

private theorem trace_weak (odd : ringChar k ≠ 2) (a b c : k) :
    |((curve a b c).frobeniusTrace:ℝ)| ≤ 1210 * Real.sqrt (residueSize k) := by
  obtain ⟨τ,ns⟩ := FiniteField.exists_nonsquare (F:=k) odd
  have nz : τ ≠ 0 := fun eq ↦ ns (eq ▸ IsSquare.zero)
  have pair : (Nat.card (affinePoints a b c τ):ℝ) + Nat.card (affinePoints a b c 1) = 2*residueSize k := by
    unfold residueSize
    exact_mod_cast twists_add odd τ ns a b c
  have trace : ((curve a b c).frobeniusTrace:ℝ) = residueSize k - Nat.card (affinePoints a b c 1) := by
    rw [frobeniusTrace_def, pointCount, Nat.card_eq_fintype_card (α:=k)]
    push_cast
    dsimp only [residueSize]
    ring
  rw [trace,abs_le]
  by_cases big : 100 ≤ Nat.card k
  · have ht := affine_weak nz odd big a b c
    have hs := affine_weak (one_ne_zero (α:=k)) odd big a b c
    constructor <;> linarith
  · have qpos : 1 ≤ residueSize k := Nat.one_le_cast.mpr Fintype.card_pos
    have root := Real.one_le_sqrt.mpr qpos
    have qsmall : residueSize k ≤ 100 := by
      rw [Nat.card_eq_fintype_card] at big
      unfold residueSize
      exact_mod_cast (by omega : Fintype.card k ≤ 100)
    have ht := Nat.cast_nonneg (α:=ℝ) (Nat.card (affinePoints a b c τ))
    have hs := Nat.cast_nonneg (α:=ℝ) (Nat.card (affinePoints a b c 1))
    constructor <;> linarith

private theorem trace_quadraticLift (odd : ringChar k ≠ 2) (a b c : k) [(curve a b c).IsElliptic] :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (A B C : E), ringChar E ≠ 2 ∧ (curve A B C).IsElliptic ∧
      Fintype.card E = (Fintype.card k)^2 ∧
      ((curve a b c).frobeniusTrace:ℝ)^2 ≤ 2*residueSize k + (curve A B C).frobeniusTrace := by
  obtain ⟨τ,ns⟩ := FiniteField.exists_nonsquare (F:=k) odd
  have : Fact (¬ IsSquare τ) := ⟨ns⟩
  have : NeZero (2:k) := ⟨Ring.two_ne_zero odd⟩
  let E := QuadraticAlgebra k τ 0
  let : Fintype E := Fintype.ofEquiv (k × k) (QuadraticAlgebra.equivProd τ 0).symm
  let φ := algebraMap k E
  let W := curve a b c
  let V := curve (φ a) (φ b) (φ c)
  have base : W.baseChange E = V := by ext <;> simp [W,V,curve,WeierstrassCurve.baseChange,WeierstrassCurve.map,φ]
  have elliptic : V.IsElliptic := base ▸ (inferInstanceAs ((W.map φ).IsElliptic))
  have card : Fintype.card E = Fintype.card k ^ 2 := by
    rw [Fintype.card_congr (QuadraticAlgebra.equivProd τ 0), Fintype.card_prod, pow_two]
  refine ⟨E,inferInstance,inferInstance,φ a,φ b,φ c,fun h ↦ odd ((Algebra.ringChar_eq k E).trans h),elliptic,card,?_⟩
  have prod := extension_le_product τ a b c
  change (W.baseChange E).pointCount ≤ _ at prod
  rw [base] at prod
  have rel : (V.pointCount:ℝ) ≤ W.pointCount * ((Nat.card (affinePoints a b c τ):ℝ)+1) := by exact_mod_cast prod
  have pair : (Nat.card (affinePoints a b c τ):ℝ) + W.pointCount = 2*residueSize k + 1 := by
    dsimp only [W,residueSize]
    rw [pointCount, Nat.cast_add, Nat.cast_one]
    have eq := congrArg (Nat.cast (R:=ℝ)) (twists_add odd τ ns a b c)
    push_cast at eq
    linarith
  rw [show (Nat.card (affinePoints a b c τ):ℝ) = 2*residueSize k+1-W.pointCount by linarith] at rel
  change (W.frobeniusTrace:ℝ)^2 ≤ 2*residueSize k + (V.frobeniusTrace:ℝ)
  simp only [frobeniusTrace_def, Nat.card_eq_fintype_card, card, Nat.cast_pow, Int.cast_sub, Int.cast_add,
    Int.cast_one, Int.cast_natCast, residueSize] at rel ⊢
  push_cast
  linarith only [rel]

/-- The sharp bound for the Frobenius trace of every smooth Weierstrass
equation with `a₁ = a₃ = 0` over every odd finite field. -/
theorem hasse (odd : ringChar k ≠ 2) (a b c : k) [(curve a b c).IsElliptic] :
    |((curve a b c).frobeniusTrace:ℝ)| ≤ 2 * Real.sqrt (residueSize k) := by
  let values : Set ℝ := {v | ∃ (L : Type) (_ : Field L) (_ : Fintype L) (A B C : L),
    ringChar L ≠ 2 ∧ (curve A B C).IsElliptic ∧ v = |((curve A B C).frobeniusTrace:ℝ)| / Real.sqrt (residueSize L)}
  have pos (L : Type) [Field L] [Fintype L] : 0 < Real.sqrt (residueSize L) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have inside : |((curve a b c).frobeniusTrace:ℝ)| / Real.sqrt (residueSize k) ∈ values :=
    ⟨k,inferInstance,inferInstance,a,b,c,odd,inferInstance,rfl⟩
  have bounded : BddAbove values := by
    refine ⟨1210,?_⟩
    rintro _ ⟨L,_,_,A,B,C,ho,_,rfl⟩
    exact (div_le_iff₀ (pos L)).mpr (trace_weak ho A B C)
  apply (div_le_iff₀ (pos k)).mp
  apply quadraticLift_sup_bound inside (div_nonneg (abs_nonneg _) (pos k).le) bounded
  rintro _ ⟨L,_,_,A,B,C,ho,hE,rfl⟩
  obtain ⟨E,field,finite,a',b',c',hodd,ell,card,lift⟩ := trace_quadraticLift ho A B C
  have member : |((curve a' b' c').frobeniusTrace:ℝ)| / Real.sqrt (residueSize E) ∈ values :=
    ⟨E,field,finite,a',b',c',hodd,ell,rfl⟩
  have upper := le_csSup bounded member
  have root : Real.sqrt (residueSize E) = residueSize L := by
    simp only [residueSize,card,Nat.cast_pow,Real.sqrt_sq (Nat.cast_nonneg _)]
  have qpos : 0 < residueSize L := Nat.cast_pos.mpr Fintype.card_pos
  rw [root,div_le_iff₀ qpos] at upper
  rw [div_pow, sq_abs, Real.sq_sqrt qpos.le, div_le_iff₀ qpos]
  linarith only [lift,le_abs_self ((curve a' b' c').frobeniusTrace:ℝ),upper]

end DimensionGrowth.EllipticQuadraticPointCount

namespace DimensionGrowth
open EllipticQuadraticPointCount

/-- Hasse's trace inequality in every odd finite field for any Weierstrass
coefficients. The singular-model trace is the trace defined by its full
projective point count, including the singular point. -/
theorem oddWeierstrass_hasse {k : Type} [Field k] [Fintype k] (odd : ringChar k ≠ 2) (W : WeierstrassCurve k) :
    |(W.frobeniusTrace:ℝ)| ≤ 2 * Real.sqrt (residueSize k) := by
  by_cases singular : W.Δ = 0
  · obtain ⟨r,cap,h⟩ := singularWeierstrass_trace W singular
    have small : |(W.frobeniusTrace:ℝ)| ≤ 1 := by
      rw [h, Int.cast_sub, Int.cast_one, Int.cast_natCast, abs_le]
      have h₁ : (r:ℝ) ≤ 2 := by exact_mod_cast cap
      constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) r]
    have qpos : 1 ≤ residueSize k := Nat.one_le_cast.mpr Fintype.card_pos
    linarith [Real.one_le_sqrt.mpr qpos]
  have : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr singular⟩
  have two : (2:k) ≠ 0 := Ring.two_ne_zero odd
  let T : WeierstrassCurve.VariableChange k := ⟨1,0,-W.a₁/2,-W.a₃/2⟩
  let V := T • W
  have a₁ : V.a₁ = 0 := by simp [V,T,WeierstrassCurve.variableChange_a₁]; field_simp; ring
  have a₃ : V.a₃ = 0 := by simp [V,T,WeierstrassCurve.variableChange_a₃]; field_simp; ring
  have eq : V = EllipticQuadraticPointCount.curve V.a₂ V.a₄ V.a₆ := by
    ext <;> first | exact a₁ | exact a₃ | rfl
  have : (EllipticQuadraticPointCount.curve V.a₂ V.a₄ V.a₆).IsElliptic :=
    eq ▸ (inferInstanceAs (T • W).IsElliptic)
  have est := EllipticQuadraticPointCount.hasse odd V.a₂ V.a₄ V.a₆
  rw [←eq] at est
  simpa only [V, variableChange_frobeniusTrace] using est

end DimensionGrowth
