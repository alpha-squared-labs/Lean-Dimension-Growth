/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Algebra.LinearAlgebra.CoordinateDimension
public import DimensionGrowth.Statements.Flags
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! Cutting the projective support at infinity over the original residue field. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

/-- A cone of affine dimension at most one has finite support in each
projective chart. The statement uses the same Krull dimension of the
vanishing ideal as the boundary hypothesis of the strong coefficient-height cutoff. -/
theorem finiteChart_of_dimAtMost_one {k : Type*} [Field k] [Infinite k] {n : ℕ}
    (S : Set (Vec k n)) (hS : dimAtMost S 1) (hcone : ∀ t : k, ∀ x ∈ S, t • x ∈ S)
    (j : Fin n) : {x ∈ S | x j = 1}.Finite := by
  classical
  let U := {x ∈ S | x j = 1}
  have finiteCoord (i : Fin n) : ((fun x : Vec k n ↦ x i) '' U).Finite := by
    obtain ⟨P, hp, hrel⟩ := coordinate_equation_of_dimension S (e := 1) hS (by decide : 1 < 2) ![i,j]
    obtain ⟨v, hv⟩ : ∃ v : Vec k 2, eval v (P * X 1) ≠ 0 := by
      by_contra! h
      exact (mul_ne_zero hp (X_ne_zero _)) (MvPolynomial.funext fun v ↦ by simpa using h v)
    rw [map_mul, eval_X] at hv
    have hn := right_ne_zero_of_mul hv
    let Q := (finSuccEquiv k 1 P).map (eval ![v 1])
    have spec (t : k) : Q.eval t = eval ![t, v 1] P :=
      (eval_eq_eval_mv_eval' ![v 1] t P).symm
    have hQ : Q ≠ 0 := by
      intro h
      have hz := spec (v 0)
      rw [h, Polynomial.eval_zero] at hz
      have he : ![v 0, v 1] = v := funext fun l ↦ by fin_cases l <;> rfl
      exact (left_ne_zero_of_mul hv) (he ▸ hz.symm)
    refine (Q.roots.toFinset.finite_toSet.preimage (mul_right_injective₀ hn).injOn).subset ?_
    rintro _ ⟨x, ⟨hx, hxj⟩, rfl⟩
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hQ).mpr
    rw [Polynomial.IsRoot, spec]
    have h := hrel _ (hcone (v 1) x hx)
    have he : (v 1 • x) ∘ ![i,j] = ![v 1*x i, v 1] := by
      funext l
      fin_cases l <;> simp [hxj]
    exact he ▸ h
  refine (Set.Finite.pi' finiteCoord).subset ?_
  intro x hx i
  exact ⟨x, hx, rfl⟩

/-- Over a finite field of characteristic greater than the number of
coordinates, some homogeneous form `∑ Xᵢ^m` misses the entire projective
support of a cone of dimension at most one. Its coefficients are already
in the residue field, even when all boundary points are nonrational. -/
theorem boundaryPowerSum_nonzero {k : Type*} [Field k] [Fintype k] {n : ℕ}
    (hc : n < ringChar k) (S : Set (Vec (Alg k) n)) (hS : dimAtMost S 1)
    (hcone : ∀ t : Alg k, ∀ x ∈ S, t • x ∈ S) :
    ∃ m > 0, ∀ x ∈ S, x ≠ 0 → ∑ i, (x i)^m ≠ 0 := by
  classical
  let T : Set (Alg k) := ⋃ j : Fin n, ⋃ i : Fin n, (fun x : Vec (Alg k) n ↦ x i) '' {x ∈ S | x j = 1}
  have hT : T.Finite := Set.finite_iUnion fun j ↦ Set.finite_iUnion fun i ↦
    (finiteChart_of_dimAtMost_one S hS hcone j).image (fun x ↦ x i)
  let l := IntermediateField.adjoin k T
  let : Finite T := hT.to_subtype
  let : FiniteDimensional k l := IntermediateField.finiteDimensional_adjoin
    fun _ _ ↦ Algebra.IsIntegral.isIntegral _
  let : Finite l := Module.finite_of_finite k
  let := Fintype.ofFinite l
  let m := Fintype.card l - 1
  have hm : m ≠ 0 := Nat.sub_ne_zero_of_lt Fintype.one_lt_card
  refine ⟨m, Nat.pos_of_ne_zero hm, ?_⟩
  intro x hx hn
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  let y := (x j)⁻¹ • x
  have hy : y ∈ S := hcone _ x hx
  have hyj : y j = 1 := inv_mul_cancel₀ hj
  have reduce (i) : (y i)^m = if y i = 0 then 0 else 1 := by
    split_ifs with hz
    · rw [hz, zero_pow hm]
    have hi : y i ∈ T := Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨i, y, ⟨hy, hyj⟩, rfl⟩⟩
    let u : l := ⟨y i, IntermediateField.subset_adjoin k T hi⟩
    have hu : u ≠ 0 := fun h ↦ hz (congrArg Subtype.val h)
    exact congrArg Subtype.val (FiniteField.pow_card_sub_one_eq_one u hu)
  let F := Finset.univ.filter fun i ↦ y i ≠ 0
  have hpos : 0 < F.card := Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hyj ▸ one_ne_zero⟩⟩
  have hcard : F.card ≤ n := (Finset.card_filter_le ..).trans_eq (by simp)
  have hcast : (F.card : Alg k) ≠ 0 := by
    let : CharP (Alg k) (ringChar k) := (Algebra.charP_iff k (Alg k) _).mp (ringChar.charP k)
    exact fun h ↦ (hcard.trans_lt hc).not_ge (Nat.le_of_dvd hpos ((CharP.cast_eq_zero_iff ..).mp h))
  have hsum : ∑ i, (y i)^m = (F.card : Alg k) := by
    simp only [reduce, ite_not, ← Finset.sum_boole, F]
  intro hz
  apply hcast
  rw [← hsum]
  simp only [y, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hz, mul_zero]

theorem boundary_map_homogeneousComponent {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (f : R →+* S) (g : Poly R n) (t : ℕ) :
    map f (homogeneousComponent t g) = homogeneousComponent t (map f g) := by
  classical
  ext d
  simp only [coeff_map, coeff_homogeneousComponent]
  split_ifs <;> simp

/-- Base change of the flat closure keeps its special zero set conical,
including after passage to the geometric residue field. -/
theorem boundarySpecialCone {K k : Type} [Field K] [Field k] (I : Ideal (Poly K 4))
    (hI : IsProjectiveIdeal I) (red : Integers K →+* k) (s : Alg k)
    (x : Vec (Alg k) 4) (hx : x ∈ zeroLocus (Alg k) (integralClosureEquations I red)) :
    s • x ∈ zeroLocus (Alg k) (integralClosureEquations I red) := by
  let J := I.comap (map (algebraMap (Integers K) K))
  let φ := (aeval (s • x) : Poly k 4 →ₐ[k] Alg k)
  change (J.map (map red)) ≤ RingHom.ker φ.toRingHom
  apply Ideal.map_le_iff_le_comap.mpr
  intro p hp
  change aeval (s • x) (map red p) = 0
  have hpart (t : ℕ) : homogeneousComponent t p ∈ J := by
    change map _ (homogeneousComponent t p) ∈ I
    rw [boundary_map_homogeneousComponent]
    exact hI.1 _ hp t
  have hz (t : ℕ) : aeval (s • x) (map red (homogeneousComponent t p)) = 0 := by
    have h := hx _ (Ideal.mem_map_of_mem (map red) (hpart t))
    rw [aeval_def, eval₂_eq_eval_map] at h ⊢
    rw [(((homogeneousComponent_isHomogeneous t p).map red).map _).eval_smul, h, mul_zero]
  conv_lhs => rw [← sum_homogeneousComponent p]
  simp only [map_sum, hz, Finset.sum_const_zero]

/-- If the part of the special-fibre cone at infinity has dimension at most one, a homogeneous
polynomial over the residue field cuts it down to the origin. The Nullstellensatz puts a power of
each coordinate in the special ideal together with the two cutting equations. -/
theorem boundarySpecial_cut {K k : Type} [Field K] [Field k] [Fintype k]
    (I : Ideal (Poly K 4)) (hI : IsProjectiveIdeal I) (red : Integers K →+* k)
    (hc : 5 < ringChar k)
    (hS : dimAtMost {x ∈ zeroLocus (Alg k) (integralClosureEquations I red) | x 0 = 0} 1) :
    ∃ m > 0, ∀ i : Fin 4, ∃ d : ℕ, X i ^ d ∈ integralClosureEquations I red ⊔
      Ideal.span ({X 0, ∑ l : Fin 4, X l ^ m} : Set (Poly k 4)) := by
  classical
  let S := {x ∈ zeroLocus (Alg k) (integralClosureEquations I red) | x 0 = 0}
  have hcone (s : Alg k) (x : Vec (Alg k) 4) (hx : x ∈ S) : s • x ∈ S :=
    ⟨boundarySpecialCone I hI red s x hx.1, by simp [Pi.smul_apply, hx.2]⟩
  obtain ⟨m, hm, avoid⟩ := boundaryPowerSum_nonzero (by omega : 4 < ringChar k) S hS hcone
  refine ⟨m, hm, fun i ↦ ?_⟩
  let J := integralClosureEquations I red ⊔ Ideal.span ({X 0, ∑ l : Fin 4, X l ^ m} : Set (Poly k 4))
  change X i ∈ J.radical
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := Alg k)]
  intro x hx
  have hx₀ : x 0 = 0 := by
    simpa using hx (X 0) (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_insert ..)) : X 0 ∈ J)
  have hs : x ∈ S := ⟨fun g hg ↦ hx g (Ideal.mem_sup_left hg), hx₀⟩
  have he : ∑ l : Fin 4, (x l)^m = 0 := by simpa using hx _ (Ideal.mem_sup_right
    (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))) :
      (∑ l : Fin 4, X l ^ m) ∈ J)
  have hx' : x = 0 := by by_contra h; exact avoid x hs h he
  simp [hx']

end DimensionGrowth
