/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.ScrollRulingIntersections
import TauCeti.RingTheory.MvPolynomial.LineRestriction

/-! Quadratic inversion along a degree-one directrix. Comparing the two
extreme normal coordinates across the base forces every quadratic numerator
to vanish on the directrix when the other block has degree at least three. -/

public noncomputable section
open MvPolynomial Module
namespace DimensionGrowth.ScrollBlocks

variable {k : Type} [Field k] [Infinite k] {n r : ℕ}

/-- A polynomial identity on a punctured line also holds at its origin. -/
theorem eval_zero_of_puncturedLine (Q : Poly k n) (x v : Vec k n)
    (van : ∀ t : k, t≠0 → eval (x+t • v) Q=0) : eval x Q=0 := by
  let P := aeval (fun i ↦ Polynomial.C (x i)+Polynomial.C (v i)*Polynomial.X) Q
  have eq : Polynomial.X*P=0 := Polynomial.funext fun t ↦ by
    by_cases e : t=0
    · simp [e]
    · simp [P,eval_aeval_C_add_C_mul_X,van t e]
  have zero := (mul_eq_zero.mp eq).resolve_left Polynomial.X_ne_zero
  simpa [P] using congrArg (Polynomial.eval 0) zero

variable (a : Fin r → ℕ) (L : Vec k n ≃ₗ[k] ((i : Fin r) → Fin (a i+1) → k))

omit [Infinite k] in
/-- If the coefficient of the long block is zero, letting the base parameter
vary traces an affine line in the original target. -/
theorem rulingMap_linear_in_base (j : Fin r) (short : ∀ i, i≠j → a i≤1)
    (u : Vec k r) (zero : u j=0) (t : k) :
    rulingMap a L (some t) u = rulingMap a L (some 0) u+
      t • (rulingMap a L (some 1) u-rulingMap a L (some 0) u) := by
  apply L.injective; ext i h
  simp only [map_add,map_smul,map_sub,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    rulingMap_finite,one_pow]
  by_cases e : i=j
  · simp [e,zero]
  · have small := short i e
    have hj := h.isLt
    rcases (show h.val=0 ∨ h.val=1 by omega) with eq | eq <;> simp [eq,mul_comm]

/-- Numerators and linear denominators satisfying the graph's cross-products
vanish along every finite parameter with zero coefficient in the long block.
No generic-point or smoothness hypothesis is required. -/
theorem directrix_finite_numerators {ι : Type*} (j : Fin r) (long : 3≤a j)
    (short : ∀ i, i≠j → a i≤1) (Q : ι → Poly k n) (deg : ∀ q,(Q q).totalDegree≤2)
    (N : ι → Module.Dual k (Vec k n)) (first last : ι)
    (hf : ∀ y, N first y=L y j 0) (hl : ∀ y, N last y=L y j (Fin.last (a j)))
    (ann : ∀ q y, L y j=0 → N q y=0)
    (cross : ∀ q z,∀ y∈scrollParameters a L, eval y (Q q)*N z y=eval y (Q z)*N q y)
    (u : Vec k r) (zero : u j=0) (t : k) (q : ι) :
    eval (rulingMap a L (some t) u) (Q q)=0 := by
  classical
  let y (b : k) := rulingMap a L (some b) u
  let v (b : k) := rulingMap a L (some b) (Pi.single j 1)
  have yzero (b : k) : L (y b) j=0 := by ext h; simp [y,rulingMap_finite,zero]
  have inPlane (b z : k) : y b+z • v b∈scrollParameters a L := by
    apply rulingPlane_subset_parameters a L (some b)
    rw [←rulingMap_range]
    exact Submodule.add_mem _ (LinearMap.mem_range_self _ _) (Submodule.smul_mem _ _ (LinearMap.mem_range_self _ _))
  have vf (b : k) : N first (v b)=1 := by simp [hf,v,rulingMap_finite]
  have vl (b : k) : N last (v b)=b^(a j) := by simp [hl,v,rulingMap_finite]
  have comp (b : k) (z : ι) : eval (y b) (Q z)=eval (y b) (Q first)*N z (v b) := by
    let P := Q z-Q first*C (N z (v b))
    have vanish : eval (y b) P=0 := by
      apply eval_zero_of_puncturedLine P (y b) (v b)
      intro s nz
      have e := cross z first _ (inPlane b s)
      simp only [map_add,map_smul,ann _ _ (yzero b),zero_add,smul_eq_mul,vf,mul_one] at e
      change eval (y b+s • v b) (Q z-Q first*C (N z (v b)))=0
      rw [map_sub,map_mul,eval_C,sub_eq_zero]
      apply (mul_right_inj' nz).mp
      linear_combination e
    simpa only [P,map_sub,map_mul,eval_C,sub_eq_zero] using vanish
  let v' := y 1-y 0
  let test (z : ι) := aeval (fun i ↦ Polynomial.C (y 0 i)+Polynomial.C (v' i)*Polynomial.X) (Q z)
  have value (z : ι) (b : k) : (test z).eval b=eval (y b) (Q z) := by
    rw [show y b=y 0+b • v' from rulingMap_linear_in_base a L j short u zero b]
    exact eval_aeval_C_add_C_mul_X ..
  have eq : test last=test first*Polynomial.X^(a j) := Polynomial.funext fun b ↦ by
    simp only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,value]
    simpa only [vl] using comp b last
  have firstZero : test first=0 := by
    by_contra ne
    have d := ((Q last).natDegree_eval₂_C_add_C_mul_X_le (RingHom.id k) (y 0) v').trans (deg last)
    change (test last).natDegree≤2 at d
    rw [eq,Polynomial.natDegree_mul ne (pow_ne_zero _ Polynomial.X_ne_zero),Polynomial.natDegree_X_pow] at d
    omega
  rw [comp,←value,firstZero,Polynomial.eval_zero,zero_mul]

/-- Polynomial vanishing for the finite directrix parameters extends to the
whole long-block kernel, including the point at infinity and the vertex. -/
theorem directrix_numerators_extend (i j : Fin r) (ij : i≠j) (one : a i=1)
    (sub : ∀ x : Vec k n, L x j=0 → x∈zeroLocus k (vanishingIdeal k (scrollParameters a L)))
    (P : Poly k n) (zero : ∀ t : k, ∀ u : Vec k r, u j=0 → eval (rulingMap a L (some t) u) P=0)
    (x : Vec k n) (hx : L x j=0) : eval x P=0 := by
  classical
  have finite (y : Vec k n) (hy : L y j=0) (nz : L y i 0≠0) : eval y P=0 := by
    obtain ⟨p,hp⟩ := (mem_parameterClosure_iff_ruling a L y).mp (sub y hy)
    rw [←rulingMap_range] at hp
    obtain ⟨u,rfl⟩ := hp
    cases p with
    | none => exact (nz (by simp [rulingMap_infinity,one])).elim
    | some t =>
      apply zero t u
      simpa [rulingMap_finite] using congrFun hy 0
  by_cases nz : L x i 0≠0
  · exact finite x hx nz
  let v := rulingMap a L (some 0) (Pi.single i (1:k))
  apply eval_zero_of_puncturedLine P x v
  intro t nt
  apply finite
  · ext h
    simp [hx,v,rulingMap_finite,Pi.single_eq_of_ne (Ne.symm ij)]
  · simpa [not_ne_iff.mp nz,v,rulingMap_finite] using nt

end DimensionGrowth.ScrollBlocks
