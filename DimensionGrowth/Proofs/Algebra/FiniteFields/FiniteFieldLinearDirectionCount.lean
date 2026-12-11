/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.PointCounting.DeterminantMethod.ProjectiveCoverResidueCount
import DimensionGrowth.Proofs.Algebra.FiniteFields.FiniteFieldQuadricCount
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.LinearSections.ProperIntersection
import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarProjection
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-! Projection of a finite-field hypersurface along a rational direction in
which its equation is linear. Away from the zero set of the slope every
parallel line contains at most one zero. Proper intersection controls the
original rational points where the slope vanishes. -/

@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

/-- Evaluation along the direction is linear with a nonzero slope polynomial
of degree strictly below that of the hypersurface equation. -/
def hasLinearDirection (F : Poly k n) : Prop :=
  ∃ (v : Vec k n) (Q : Poly k n), v ≠ 0 ∧ Q ≠ 0 ∧ Q.totalDegree < F.totalDegree ∧
    ∀ x t, eval (t • v+x) F = eval x F + t*eval x Q

/-- A polynomial with degree one in the first coordinate admits projection
along that coordinate, even when the ground field is finite. -/
theorem hasLinearDirection_of_degreeOfHead {F : Poly k (n+1)} (head : F.degreeOf 0 = 1) :
    hasLinearDirection F := by
  let P := finSuccEquiv k n F
  have deg : P.natDegree = 1 := (natDegree_finSuccEquiv F).trans head
  have np : P ≠ 0 := fun z ↦ by simp [z] at deg
  have slope : P.coeff 1 ≠ 0 := deg ▸ Polynomial.leadingCoeff_ne_zero.mpr np
  let Q := rename (Fin.succ : Fin n → Fin (n+1)) (P.coeff 1)
  have small := totalDegree_coeff_finSuccEquiv_add_le F 1 slope
  change (P.coeff 1).totalDegree + 1 ≤ F.totalDegree at small
  have nv : (Pi.single 0 1 : Vec k (n+1)) ≠ 0 :=
    fun z ↦ (one_ne_zero : (1:k) ≠ 0) (by simpa using congrFun z 0)
  refine ⟨Pi.single 0 1,Q,nv,(rename_injective _ (Fin.succ_injective n)).ne slope,?_,?_⟩
  · exact (totalDegree_rename_le _ _).trans_lt (by omega)
  intro x t
  have val (a : k) : eval (Fin.cons a (Fin.tail x)) F =
      eval (Fin.tail x) (P.coeff 1)*a + eval (Fin.tail x) (P.coeff 0) := by
    rw [eval_eq_eval_mv_eval']
    change Polynomial.eval a (P.map _) = _
    conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one deg.le]
    simp
  have coords : t • Pi.single 0 1 + x = Fin.cons (t+x 0) (Fin.tail x) := by
    funext i
    cases i using Fin.cases <;> simp [Fin.tail]
  have slopeValue : eval x Q = eval (Fin.tail x) (P.coeff 1) := eval_rename _ _ _
  have orig := val (x 0)
  rw [Fin.cons_self_tail] at orig
  rw [coords,val,orig,slopeValue]
  ring

private theorem linearDirection_offSlope [Fintype k] {F Q : Poly k (n+1)}
    {v : Vec k (n+1)} (nv : v ≠ 0)
    (line : ∀ x t, eval (t • v+x) F = eval x F + t*eval x Q) :
    {x : Vec k (n+1) | eval x F = 0 ∧ eval x Q ≠ 0}.ncard ≤ Fintype.card k ^ n := by
  let W := k ∙ v
  let S := {x | eval x F = 0 ∧ eval x Q ≠ 0}
  have inj : S.InjOn W.mkQ := by
    intro x hx y hy eq
    obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp ((Submodule.Quotient.eq W).mp eq)
    have z := line y s
    rw [hs,sub_add_cancel,show eval x F = 0 from hx.1,show eval y F = 0 from hy.1,zero_add] at z
    have scalar : s = 0 := (mul_eq_zero.mp z.symm).resolve_right hy.2
    exact sub_eq_zero.mp (by rw [← hs,scalar,zero_smul])
  have dim : finrank k (Vec k (n+1) ⧸ W) = n := by
    have d := W.finrank_quotient_add_finrank
    rw [show finrank k W = 1 from finrank_span_singleton nv,finrank_fin_fun] at d
    exact Nat.add_right_cancel d
  let _ := Fintype.ofFinite (Vec k (n+1) ⧸ W)
  have bound := Set.ncard_le_ncard_of_injOn W.mkQ (t := Set.univ) (fun _ _ ↦ Set.mem_univ _) inj
  simpa only [Set.ncard_univ,Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K := k)
    (V := Vec k (n+1) ⧸ W),dim] using bound

/-- The common zeros of a geometrically irreducible hypersurface of degree
at most `δ` and a nonzero equation of smaller degree. The constant is
uniform in both equations and the finite ground field, in every characteristic. -/
theorem finiteFieldProperIntersection_count (n δ : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ (k : Type) [Field k] [Fintype k] (F Q : Poly k (n+1)),
      Irreducible (geometric F) → F.totalDegree ≤ δ → Q ≠ 0 → Q.totalDegree < F.totalDegree →
      CardBound {x : Vec k (n+1) | eval x F = 0 ∧ eval x Q = 0} (C*residueSize k^(n-1)) := by
  let D := max 2 δ
  obtain ⟨c,cnt⟩ := finiteFieldConstructible_count ((n+1)+D+1) (n+1)
  refine ⟨max 0 c,le_max_left ..,?_⟩
  intro k _ _ F Q irr deg nz lower
  let ι := algebraMap k (Alg k)
  have degree (P : Poly k (n+1)) : (geometric P).totalDegree = P.totalDegree := by
    simp only [geometric,totalDegree,support_map_of_injective _ (algebraMap k (Alg k)).injective]
  have nonzero : geometric Q ≠ 0 := fun z ↦ nz
    (MvPolynomial.map_injective ι ι.injective (z.trans (map_zero _).symm))
  have proper : ¬geometric F ∣ geometric Q := by
    intro divides
    have le := totalDegree_le_of_dvd_of_isDomain divides nonzero
    rw [degree,degree] at le
    exact lower.not_ge le
  let X : Chart (Alg k) (n+1) := ⟨[geometric F,geometric Q],[]⟩
  have mem (x) : x ∈ X.carrier ↔ eval x (geometric F) = 0 ∧ eval x (geometric Q) = 0 := by
    simp [X,Chart.carrier]
  have bounded : X.bounded D := by
    refine ⟨by simp [X,D],?_⟩
    intro H hH
    have cases : H = geometric F ∨ H = geometric Q := by simpa [X] using hH
    rcases cases with rfl | rfl
    · exact (degree _).le.trans (deg.trans (le_max_right ..))
    · exact (degree _).le.trans (lower.le.trans (deg.trans (le_max_right ..)))
  have dim : dimAtMost X.carrier (↑(n-1:ℕ)) := by
    rcases Set.eq_empty_or_nonempty X.carrier with empty | present
    · exact Or.inl empty
    obtain ⟨r,eq,le⟩ := properIntersection_dimension _ _ irr proper X.carrier present
      (fun x hx ↦ ((mem x).mp hx).1) (fun x hx ↦ ((mem x).mp hx).2)
    exact Or.inr ⟨r,eq,by exact_mod_cast (show r ≤ n-1 by omega)⟩
  have bound := cnt k _ (n-1) (Chart.complexity_carrier bounded) dim
  apply (bound.subset ?_).weaken (mul_le_mul_of_nonneg_right (le_max_right ..) (by unfold residueSize; positivity))
  intro x hx
  apply (mem (ι ∘ x)).mpr
  exact ⟨(map_eval ι x F).symm.trans (by rw [hx.1,map_zero]),
    (map_eval ι x Q).symm.trans (by rw [hx.2,map_zero])⟩

/-- Projection along a rational linear direction gives leading coefficient
one and an error of order `q^(n-1)` for every fixed dimension and degree. -/
theorem finiteFieldLinearDirection_count (n δ : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ (k : Type) [Field k] [Fintype k] (F : Poly k (n+1)),
      Irreducible (geometric F) → F.totalDegree ≤ δ → hasLinearDirection F →
      CardBound {x : Vec k (n+1) | eval x F = 0} (residueSize k^n + C*residueSize k^(n-1)) := by
  obtain ⟨C,pos,exceptional⟩ := finiteFieldProperIntersection_count n δ
  refine ⟨C,pos,?_⟩
  rintro k _ _ F irr degree ⟨v,Q,nv,nq,lower,line⟩
  let U := {x : Vec k (n+1) | eval x F = 0 ∧ eval x Q ≠ 0}
  let E := {x : Vec k (n+1) | eval x F = 0 ∧ eval x Q = 0}
  have cover : {x : Vec k (n+1) | eval x F = 0} ⊆ U ∪ E := by
    intro x hx
    by_cases h : eval x Q = 0
    · exact Or.inr ⟨hx,h⟩
    · exact Or.inl ⟨hx,h⟩
  have openCount : (U.ncard:ℝ) ≤ residueSize k^n := by
    unfold residueSize
    exact_mod_cast linearDirection_offSlope nv line
  have bound : {x : Vec k (n+1) | eval x F = 0}.ncard ≤ U.ncard + E.ncard :=
    (Set.ncard_le_ncard cover).trans (Set.ncard_union_le ..)
  refine ⟨Set.toFinite _,?_⟩
  exact (Nat.cast_le.mpr bound).trans (by
    rw [Nat.cast_add]
    exact add_le_add openCount (exceptional k F Q irr degree nq lower).2)

/-- For the determinant input it suffices to bound the hypersurfaces for
which projection along a rational linear direction is unavailable. -/
theorem finiteFieldCountAt_of_withoutLinear (n δ : ℕ) (hn : 1 ≤ n)
    (remaining : ∃ C q₀ : ℝ, 0 ≤ C ∧ 1 ≤ q₀ ∧ ∀ (k : Type) [Field k] [Fintype k],
      q₀ ≤ Fintype.card k → ∀ F : Poly k (n+1), F.totalDegree = δ → Irreducible (geometric F) →
      ¬ hasLinearDirection F → let q := residueSize k
      CardBound {y : Vec k (n+1) | eval y F = 0} (q^n + C*q^((n:ℝ)-1/2))) :
    finiteFieldHypersurfaceCountAt n δ := by
  obtain ⟨a,ap,linear⟩ := finiteFieldLinearDirection_count n δ
  obtain ⟨c,q₀,cp,one,other⟩ := remaining
  refine ⟨max a c,q₀,ap.trans (le_max_left ..),one,?_⟩
  intro k _ _ large F deg irr q
  have qone : 1 ≤ q := one.trans large
  have positive : 0 ≤ q^((n:ℝ)-1/2) := Real.rpow_nonneg (zero_le_one.trans qone) _
  by_cases direction : hasLinearDirection F
  · have smaller : q^(n-1) ≤ q^((n:ℝ)-1/2) := by
      rw [← Real.rpow_natCast,Nat.cast_sub hn,Nat.cast_one]
      exact Real.rpow_le_rpow_of_exponent_le qone (by linarith)
    exact (linear k F irr deg.le direction).weaken (add_le_add le_rfl
      ((mul_le_mul_of_nonneg_left smaller ap).trans (mul_le_mul_of_nonneg_right (le_max_left ..) positive)))
  · exact (other k large F deg irr direction).weaken (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (le_max_right ..) positive))

end DimensionGrowth
