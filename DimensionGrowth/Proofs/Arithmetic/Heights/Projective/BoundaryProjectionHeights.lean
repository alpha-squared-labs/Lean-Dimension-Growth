/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.Specialization.SpecializationExceptions
import Mathlib.NumberTheory.Height.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.Notation

/-! The height condition on rational boundary points in the strong coefficient-height cutoff. On each
horizontal row of projection centres, the two projected coordinates are
a pair of linear polynomials in the column index. At most one row passes
through any chosen affine point at infinity in the centre chart. -/

@[expose] public noncomputable section
open NumberField Matrix
open scoped Classical BigOperators
namespace DimensionGrowth

def projectedBoundaryPair {K : Type} [Field K] (u : ℤ × ℤ) (z : Vec K 3) : Vec K 2 :=
  ![z 0-(u.1:K)*z 2,z 1-(u.2:K)*z 2]

private def boundaryRowForms {K : Type} [Field K] (s : ℤ) (z : Vec K 3) : Fin 2 → Polynomial K :=
  ![Polynomial.C (z 0) + Polynomial.C (-z 2)*Polynomial.X,Polynomial.C (z 1-(s:K)*z 2)]

private theorem rowForms_degree {K : Type} [Field K] (s : ℤ) (z : Vec K 3) :
    ∀ j, ((boundaryRowForms s z) j).natDegree ≤ 1 := by
  intro j
  fin_cases j
  · apply Polynomial.natDegree_add_le_of_degree_le
    · simp
    · exact (Polynomial.natDegree_C_mul_le ..).trans (by simp)
  · change (Polynomial.C (z 1-(s:K)*z 2)).natDegree ≤ 1
    rw [Polynomial.natDegree_C]
    decide

private theorem rowForms_free {K : Type} [Field K] (s : ℤ) (z : Vec K 3) (nz : z ≠ 0)
    (avoid : ¬ (z 2 ≠ 0 ∧ z 1 = (s:K)*z 2)) (v : Alg K) :
    ∃ j, ((boundaryRowForms s z) j).eval₂ (algebraMap K (Alg K)) v ≠ 0 := by
  by_cases first : z 1 = (s:K)*z 2
  · have z2 : z 2 = 0 := by_contra fun non ↦ avoid ⟨non,first⟩
    have z1 : z 1 = 0 := by simp [first,z2]
    have z0 : z 0 ≠ 0 := fun zero ↦ nz (funext fun j ↦ by fin_cases j <;> simp [zero,z1,z2])
    exact ⟨0,by simpa [boundaryRowForms,z2] using z0⟩
  · exact ⟨1,by simpa [boundaryRowForms,← map_sub] using sub_ne_zero.mpr first⟩

private theorem rowForms_image {K : Type} [Field K] (s t : ℤ) (z : Vec K 3) :
    (fun j ↦ ((boundaryRowForms s z) j).eval (t:K)) = projectedBoundaryPair (t,s) z := by
  funext j
  fin_cases j <;> simp [boundaryRowForms,projectedBoundaryPair]
  ring

private theorem rowForms_recoverHeight (K : Type) [Field K] [NumberField K] (s : ℤ) :
    ∃ D ≥ (1:ℝ), ∀ z : Vec K 3, Height.mulHeight z ≤
      D*Height.mulHeight (polynomialArray (boundaryRowForms s z) 1) := by
  let A : Matrix (Fin 3) (Fin 3) K := !![1,0,0; 0,1,-(s:K); 0,0,-1]
  let entries (ij : Fin 3 × Fin 3) := A ij.1 ij.2
  let D := (Nat.card (Fin 3):ℝ)^Height.totalWeight K * Height.mulHeight entries
  let select : Fin 3 → Fin 2 × Fin (1+1) := ![(0,0),(1,0),(0,1)]
  refine ⟨max 1 D,le_max_left ..,fun z ↦ ?_⟩
  let y := polynomialArray (boundaryRowForms s z) 1
  have recover : z = A *ᵥ (y ∘ select) := by
    funext j
    fin_cases j <;> simp [A,y,select,Matrix.mulVec,dotProduct,Fin.sum_univ_three,
      polynomialArray,boundaryRowForms]
  calc
    Height.mulHeight z = Height.mulHeight (A *ᵥ (y ∘ select)) := congrArg Height.mulHeight recover
    _ ≤ D*Height.mulHeight (y ∘ select) := Height.mulHeight_linearMap_apply_le entries _
    _ ≤ _ := mul_le_mul (le_max_right ..) (Height.mulHeight_comp_le select y)
      (Height.mulHeight_pos _).le (zero_le_one.trans (le_max_left ..))

/-- At most N times the side length many centres in any fixed square
integer grid can lose the prescribed height or give the zero pair.
The loss count N is independent of the grid and of the point. -/
theorem boundaryPair_heightExceptions (K : Type) [Field K] [NumberField K] (τ : ℝ) (pos : 0 < τ) (lt : τ ≤ 1) :
    ∃ N : ℕ, ∀ T : Finset ℤ, ∃ C ≥ (1:ℝ), ∀ z : Vec K 3, z ≠ 0 →
      ∃ bad : Finset (ℤ × ℤ), bad.card ≤ N*T.card ∧
        ∀ u ∈ T ×ˢ T, u ∉ bad → projectedBoundaryPair u z ≠ 0 ∧
          Height.mulHeight z^(1-τ) ≤ C*Height.mulHeight (projectedBoundaryPair u z) := by
  obtain ⟨R,specialize⟩ := polynomialTuple_heightExceptions K 2 1 τ pos
  refine ⟨R+1,fun T ↦ ?_⟩
  obtain ⟨D,hD,nodes⟩ := specialize T
  choose W hW recover using rowForms_recoverHeight K
  let V := 1+∑ s ∈ T, W s
  have oneV : 1 ≤ V := le_add_of_nonneg_right (Finset.sum_nonneg fun s _ ↦ zero_le_one.trans (hW s))
  have cap (s : ℤ) (hs : s ∈ T) : W s ≤ V :=
    (Finset.single_le_sum (fun i _ ↦ zero_le_one.trans (hW i)) hs).trans (le_add_of_nonneg_left zero_le_one)
  have ex := sub_nonneg.mpr lt
  refine ⟨V^(1-τ)*D,one_le_mul_of_one_le_of_one_le (Real.one_le_rpow oneV ex) hD,?_⟩
  intro z nz
  let rows := T.filter (fun s : ℤ ↦ z 2 ≠ 0 ∧ z 1 = (s:K)*z 2)
  have smallRows : rows.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨ne,ea⟩ := (Finset.mem_filter.mp ha).2
    have eb := (Finset.mem_filter.mp hb).2.2
    exact Int.cast_injective (α := K) (mul_right_cancel₀ ne (ea.symm.trans eb))
  let S := T \ rows
  have avoid (s : S) : ¬ (z 2 ≠ 0 ∧ z 1 = (s.val:K)*z 2) := fun h ↦
    (Finset.mem_sdiff.mp s.property).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp s.property).1,h⟩)
  choose b sub bound high using fun s : S ↦ nodes (boundaryRowForms s.val z) (rowForms_degree _ _)
    (rowForms_free _ _ nz (avoid s))
  let rest := Finset.univ.biUnion fun s : S ↦ b s ×ˢ {s.val}
  have restCard : rest.card ≤ T.card*R := calc
    _ ≤ ∑ s : S, (b s ×ˢ {s.val}).card := Finset.card_biUnion_le
    _ ≤ ∑ _s : S, R := Finset.sum_le_sum fun s _ ↦ by simpa using bound s
    _ ≤ _ := by simpa using Nat.mul_le_mul_right R (Finset.card_le_card (Finset.sdiff_subset (s := T) (t := rows)))
  refine ⟨(T ×ˢ rows) ∪ rest,?_,?_⟩
  · have c := Finset.card_union_le (T ×ˢ rows) rest
    rw [Finset.card_product] at c
    exact c.trans ((Nat.add_le_add (Nat.mul_le_mul_left _ smallRows) restCard).trans_eq (by ring))
  intro u hu outside
  obtain ⟨ht,hs⟩ := Finset.mem_product.mp hu
  have row : u.2 ∈ S := Finset.mem_sdiff.mpr ⟨hs,fun mem ↦ outside (Finset.mem_union_left _ (Finset.mem_product.mpr ⟨ht,mem⟩))⟩
  let i : S := ⟨u.2,row⟩
  have good : u.1 ∉ b i := fun mem ↦ outside (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨i,Finset.mem_univ _,Finset.mem_product.mpr ⟨mem,Finset.mem_singleton_self _⟩⟩))
  have imageEq := rowForms_image u.2 u.1 z
  have nt : projectedBoundaryPair u z ≠ 0 := by
    obtain ⟨j,nj⟩ := rowForms_free u.2 z nz (avoid i) (algebraMap K (Alg K) (u.1:K))
    intro zero
    apply nj
    rw [Polynomial.eval₂_at_apply]
    simpa using congrArg (algebraMap K (Alg K)) ((congrFun imageEq j).trans (congrFun zero j))
  refine ⟨nt,?_⟩
  have boundInput := (recover u.2 z).trans (mul_le_mul_of_nonneg_right (cap _ hs) (Height.mulHeight_pos _).le)
  have big := high i u.1 ht good
  rw [imageEq] at big
  calc
    _ ≤ (V*Height.mulHeight (polynomialArray (boundaryRowForms u.2 z) 1))^(1-τ) :=
      Real.rpow_le_rpow (Height.mulHeight_pos _).le boundInput ex
    _ = _ := Real.mul_rpow (zero_le_one.trans oneV) (Height.mulHeight_pos _).le
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left big (Real.rpow_nonneg (zero_le_one.trans oneV) _)

/-- The same bounded centre retains the relative height of every one of
at most e rational boundary points and avoids any additional set of at
most D times the side length many exceptional grid nodes. -/
theorem simultaneousBoundaryProjection (K : Type) [Field K] [NumberField K] (e D : ℕ)
    (τ : ℝ) (pos : 0 < τ) (lt : τ ≤ 1) :
    ∃ (m : ℕ) (C : ℝ), 0 < m ∧ 1 ≤ C ∧
      let T : Finset ℤ := (Finset.range m).map Nat.castEmbedding
      ∀ (Z : Finset (Vec K 3)), Z.card ≤ e → (∀ z ∈ Z, z ≠ 0) →
      ∀ forbidden : Finset (ℤ × ℤ), forbidden.card ≤ D*m →
        ∃ u ∈ T ×ˢ T, u ∉ forbidden ∧ ∀ z ∈ Z, projectedBoundaryPair u z ≠ 0 ∧
          Height.mulHeight z^(1-τ) ≤ C*Height.mulHeight (projectedBoundaryPair u z) := by
  obtain ⟨N,exceptions⟩ := boundaryPair_heightExceptions K τ pos lt
  let m := e*N+D+1
  let T : Finset ℤ := (Finset.range m).map Nat.castEmbedding
  have count : T.card = m := by simp [T]
  obtain ⟨C,hC,chooseBad⟩ := exceptions T
  refine ⟨m,C,Nat.zero_lt_succ _,hC,?_⟩
  intro _ Z size nonzero forbidden card
  choose bad bound keep using fun z : Z ↦ chooseBad z.val (nonzero z.val z.property)
  let allBad := Finset.univ.biUnion bad
  have cost : allBad.card ≤ e*N*m := calc
    _ ≤ ∑ z : Z, (bad z).card := Finset.card_biUnion_le
    _ ≤ ∑ _z : Z, N*T.card := Finset.sum_le_sum fun z _ ↦ bound z
    _ = Z.card*(N*m) := by simp [count]
    _ ≤ _ := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ size
  have more : (forbidden ∪ allBad).card < (T ×ˢ T).card := calc
    _ ≤ forbidden.card+allBad.card := Finset.card_union_le .. 
    _ ≤ D*m+(e*N)*m := Nat.add_le_add card cost
    _ < _ := by
      rw [← Nat.add_mul,Finset.card_product,count]
      exact Nat.mul_lt_mul_of_pos_right (by dsimp [m]; omega) (Nat.zero_lt_succ _)
  obtain ⟨u,hu,ok⟩ := Finset.not_subset.mp (fun sub ↦ more.not_ge (Finset.card_le_card sub))
  refine ⟨u,hu,fun h ↦ ok (Finset.mem_union_left _ h),?_⟩
  intro z hz
  exact keep ⟨z,hz⟩ u hu (fun h ↦ ok (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨⟨z,hz⟩,Finset.mem_univ _,h⟩)))

end DimensionGrowth
