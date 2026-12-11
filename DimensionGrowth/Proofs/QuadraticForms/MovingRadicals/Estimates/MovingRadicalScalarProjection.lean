/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalSingleCurveRows
public import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarProjection
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.LargePencils.LargePencilScalarFibres

/-! Projection of a scalar family already supported on a proper locus
of the physical grid. Its lower row keeps that locus, and the full
exceptional-scalar fibre supplies the second row. -/
public noncomputable section
open Matrix Module MvPolynomial Finset
open scoped Classical
namespace DimensionGrowth.MovingRadical
open Pencil

theorem supportedScalarProjection_unmasked (projection : Claim.projectScalarStrata) (N b b₀ j j₀ : ℕ) (wide : 7≤N) (cap : j≤(N+2)+(N+2))
    (cap₀ : j₀≤(N+2)+(N+2)) (α β A : ℝ) (ap : 0≤A) (budget₀ : 6*α-j₀≤5*(N:ℝ)-6)
    (budget : 6*β-j≤5*(N:ℝ)-6) :
    ∃ (C : ℝ) (d : ℕ),0≤C ∧ ∀ (k : Type) [Field k] [Fintype k],
    let n := N+2
    ∀ (S₀ : Set (Vec (Alg k) (n+n))) (S : Vec (Alg k) (n+n) → Set (Vec (Alg k) 2))
      (T : Vec k (n+n) → Vec k 2 → ℂ),complexity S₀ b₀ → codimAtLeast S₀ j₀ →
      complexity (joint S) b → (∀ a,codimAtLeast {z | a∈S z} j) →
      (∀ z,scalarPlaneAverage (T z)≠0 → geomGrid S₀ z) →
      (∀ z,‖scalarPlaneAverage (T z)‖≤A*residueSize k^β) →
      (∀ z a,‖T z a‖≤A*residueSize k^(α+1)) →
      (∀ z a,¬geomGrid (S (extendVec (algebraMap k (Alg k)) z)) a → ‖T z a‖≤A*residueSize k^α) →
      fitsFifth (fun z ↦ scalarPlaneAverage (T z)) C d := by
  let n := N+2
  obtain ⟨H,d,strata⟩ := projection (n+n) b
  let B := max 0 H
  let C := A*(1+B)
  have nb : 0≤B := le_max_left ..
  have ac : A≤C := le_mul_of_one_le_right ap (by linarith)
  have nC := ap.trans ac
  let k₀ := n+n+Fintype.card Bool*(n+n+max (n+n+1) b₀)+Fintype.card Bool
  let k₁ := n+n+Fintype.card Bool*(n+n+max (n+n+1) d)+Fintype.card Bool
  refine ⟨C+C,k₀+k₁,add_nonneg nC nC,?_⟩
  intro k _ _ _ S₀ S T c₀ cod₀ small slices support total upper lower
  let q := residueSize k
  have qp : 0<q := Nat.cast_pos.mpr Fintype.card_pos
  have qo : 1≤q := by change (1:ℝ)≤(Fintype.card k:ℝ);exact_mod_cast Fintype.card_pos (α:=k)
  let Z := {z | (S z).Nonempty ∧ affineDim (S z)=(2:ℕ)}
  obtain ⟨cx,cod,_⟩ := strata k S 2 j small le_rfl slices
  have high : codimAtLeast Z j := by simpa only [Nat.sub_self,Nat.sub_zero,Z] using cod
  let G (z : Vec k (n+n)) := scalarPlaneAverage (T z)
  let P (z : Vec k (n+n)) := geomGrid Z z
  have off (z : Vec k (n+n)) (full : ¬P z) : ‖G z‖≤C*q^α := by
    let y := extendVec (algebraMap k (Alg k)) z
    apply average_norm_le
    let X := univ.filter (geomGrid (S y) : Vec k 2 → Prop)
    have count : (X.card:ℝ)≤B*q := by
      rcases (S y).eq_empty_or_nonempty with empty|inhabited
      · have none : X=∅ := by ext a; simp [X,geomGrid,empty]
        rw [none,card_empty,Nat.cast_zero]; exact mul_nonneg nb qp.le
      have dim := dimAtMost_of_affineDim_le (S y) ((affineDim_mono (Set.subset_univ _)).trans_eq (affineDim_univ 2))
      rcases dim with none|⟨t,ht,le⟩
      · exact (inhabited.ne_empty none).elim
      have top : t≤2 := by exact_mod_cast le
      have one : t≤1 := by
        by_contra! bad
        obtain rfl : t=2 := by omega
        exact full ⟨inhabited,ht⟩
      have points := (strata k S t j small top slices).2.2 y ⟨inhabited,ht⟩
      have same : (X : Set (Vec k 2))={a | geomGrid (S y) a} := by ext a; simp [X]
      have cnt := points.2
      rw [←same,Set.ncard_coe_finset] at cnt
      exact cnt.trans (mul_le_mul (le_max_right ..) ((pow_le_pow_right₀ qo one).trans_eq (pow_one _))
        (pow_nonneg qp.le _) nb)
    have term (a : Vec k 2) : ‖T z a‖ ≤ A*q^α + (if a∈X then A*q^(α+1) else 0) := by
      by_cases yes : a∈X
      · simp only [yes,ite_true]; exact (upper z a).trans (le_add_of_nonneg_left (mul_nonneg ap (Real.rpow_nonneg qp.le _)))
      · simp only [yes,ite_false,add_zero]; exact lower z a (fun h ↦ yes (mem_filter.mpr ⟨mem_univ _,h⟩))
    calc
      _ ≤ ∑ a, (A*q^α + (if a∈X then A*q^(α+1) else 0)) := sum_le_sum fun a _ ↦ term a
      _ = q^2*(A*q^α)+X.card*(A*q^(α+1)) := by simp [sum_add_distrib,q,residueSize]
      _ ≤ q^2*(A*q^α)+(B*q)*(A*q^(α+1)) := add_le_add le_rfl
        (mul_le_mul_of_nonneg_right count (mul_nonneg ap (Real.rpow_nonneg qp.le _)))
      _ = _ := by change _=q^2*(C*q^α); rw [Real.rpow_add_one qp.ne']; dsimp only [C]; ring
  have zero (e : ℝ) : ‖(0:ℂ)‖≤C*q^e := norm_zero.trans_le (mul_nonneg nC (Real.rpow_nonneg qp.le _))
  have lo := supportedFifthRows N b₀ j₀ wide α C nC budget₀ cap₀ S₀ c₀ cod₀ (fun z ↦ if P z then 0 else G z)
    (fun z ↦ by by_cases h : P z
                · rw [ite_eq_left h];exact zero _
                · rw [ite_eq_right h];exact off z h)
    (fun z nz ↦ support z (fun gone ↦ nz (by simp only [show G z=0 from gone,ite_self])))
  have hi := supportedFifthRows N d j wide β C nC budget cap Z cx high (fun z ↦ if P z then G z else 0)
    (fun z ↦ by by_cases h : P z
                · rw [ite_eq_left h];exact (total z).trans (mul_le_mul_of_nonneg_right ac (Real.rpow_nonneg qp.le _))
                · rw [ite_eq_right h];exact zero _)
    (fun z nz ↦ by by_contra h;exact nz (ite_eq_right h))
  apply (fitsFifth_add nC nC lo hi).of_norm_le
  intro z;by_cases yes : P z <;> simp [yes,G]

theorem supportedScalarProjection (N b b₀ j j₀ : ℕ) (wide : 7≤N) (cap : j≤(N+2)+(N+2))
    (cap₀ : j₀≤(N+2)+(N+2)) (α β A : ℝ) (ap : 0≤A) (budget₀ : 6*α-j₀≤5*(N:ℝ)-6)
    (budget : 6*β-j≤5*(N:ℝ)-6) :
    ∃ (C : ℝ) (d : ℕ),0≤C ∧ ∀ (k : Type) [Field k] [Fintype k],
    let n := N+2
    ∀ (S₀ : Set (Vec (Alg k) (n+n))) (S : Vec (Alg k) (n+n) → Set (Vec (Alg k) 2))
      (T : Vec k (n+n) → Vec k 2 → ℂ),complexity S₀ b₀ → codimAtLeast S₀ j₀ →
      complexity (joint S) b → (∀ a,codimAtLeast {z | a∈S z} j) →
      (∀ z,scalarPlaneAverage (T z)≠0 → geomGrid S₀ z) →
      (∀ z,‖scalarPlaneAverage (T z)‖≤A*residueSize k^β) →
      (∀ z a,‖T z a‖≤A*residueSize k^(α+1)) →
      (∀ z a,¬geomGrid (S (extendVec (algebraMap k (Alg k)) z)) a → ‖T z a‖≤A*residueSize k^α) →
      fitsFifth (fun z ↦ if front (n:=n) z=0 then 0 else scalarPlaneAverage (T z)) C d := by
  obtain ⟨C,d,nn,rows⟩ := supportedScalarProjection_unmasked projectScalarStrata N b b₀ j j₀ wide cap cap₀ α β A ap budget₀ budget
  refine ⟨C,d,nn,?_⟩
  intro k _ _ n S₀ S T c₀ cod₀ small slices support total upper lower
  apply (rows k S₀ S T c₀ cod₀ small slices support total upper lower).of_norm_le
  intro z; split_ifs <;> simp

end DimensionGrowth.MovingRadical
