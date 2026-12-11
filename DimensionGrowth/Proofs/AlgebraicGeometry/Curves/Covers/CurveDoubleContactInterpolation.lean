/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.Fintype.Order
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.Valuation.IsTrivialOn
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Interpolation in a finite free affine algebra over the parameter line.
After division by a modulus times a sufficiently large monic denominator, bounded
representatives of every prescribed residue class are simultaneously regular
at all the chosen places above infinity. -/

@[expose] public noncomputable section
open Polynomial Module

namespace DimensionGrowth.CurveInterpolation

variable {k A ι : Type*} [Field k] [CommRing A] [Algebra k[X] A] [Fintype ι]

/-- Reduce each coordinate in a polynomial basis modulo a monic polynomial.
The resulting representative has degree less than the denominator in every
coordinate and still realizes the prescribed residue class in the algebra. -/
theorem exists_bounded_representative (b : Basis ι k[X] A) {h : k[X]} (monic : h.Monic)
    (a : A) : ∃ r : ι → k[X], (∀ i, (r i).degree < h.degree) ∧
      algebraMap k[X] A h ∣ a - ∑ i, r i • b i := by
  classical
  let r (i : ι) := b.repr a i %ₘ h
  let q (i : ι) := b.repr a i /ₘ h
  refine ⟨r, fun i ↦ degree_modByMonic_lt _ monic, ∑ i, q i • b i, ?_⟩
  have coords (i : ι) : b.repr a i • b i = r i • b i + algebraMap k[X] A h * (q i • b i) := by
    rw [← Algebra.smul_def h, ← mul_smul, ← add_smul, modByMonic_add_div]
  apply sub_eq_iff_eq_add.mpr
  calc
    a = ∑ i, b.repr a i • b i := (b.sum_repr a).symm
    _ = _ := by simp_rw [coords, Finset.sum_add_distrib, ← Finset.mul_sum]; rw [add_comm]

variable {F Γ ν : Type*} [Field F] [Algebra k F] [LinearOrderedCommGroupWithZero Γ]
  [MulArchimedean Γ] [Finite ν]

/-- Every residue modulo a monic polynomial `H` has a representative regular
at infinity after division by `H * h`, once the monic factor `h` has large
enough degree. Both polynomials and the residue data can vary independently. -/
theorem exists_regular_representative (b : Basis ι k[X] A) (e : A →+* F) (t : F)
    (base : ∀ g : k[X], e (algebraMap k[X] A g) = g.aeval t)
    (v : ν → Valuation F Γ) [∀ j, (v j).IsTrivialOn k] (pole : ∀ j, 1 < v j t) :
    ∃ N : ℕ, ∀ H h : k[X], H.Monic → h.Monic → N ≤ h.natDegree → ∀ a : A,
      ∃ r : A, (algebraMap k[X] A H ∣ a - r) ∧
        ∀ j, v j (e r / (H.aeval t * h.aeval t)) ≤ 1 := by
  classical
  choose bound le_bound using fun (z : ν × ι) ↦
    MulArchimedean.arch (v z.1 (e (b z.2))) (pole z.1)
  obtain ⟨N, uniform⟩ := Finite.exists_le bound
  refine ⟨N, fun H h monicH monic large a ↦ ?_⟩
  obtain ⟨r,degree,congruent⟩ := exists_bounded_representative b monicH a
  refine ⟨∑ i, r i • b i, congruent, fun j ↦ ?_⟩
  have modulus := valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X t (pole j) monicH.ne_zero
  have denom := valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X t (pole j) monic.ne_zero
  rw [Valuation.map_div,map_mul,modulus,denom,div_le_one₀
    (mul_pos (pow_pos (zero_lt_one.trans (pole j)) _) (pow_pos (zero_lt_one.trans (pole j)) _)),map_sum]
  apply (v j).map_sum_le
  intro i _
  rw [Algebra.smul_def, map_mul, map_mul, base]
  by_cases zero : r i = 0
  · simp [zero]
  rw [valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X t (pole j) zero]
  apply mul_le_mul' (pow_le_pow_right₀ (pole j).le (natDegree_lt_natDegree zero (degree i)).le)
  exact (le_bound (j,i)).trans (pow_le_pow_right₀ (pole j).le ((uniform (j,i)).trans large))

omit [Algebra k[X] A] in
/-- Arbitrary values at distinct rational points of an affine algebra
are simultaneous residues. The evaluation kernels are different maximal
ideals because the maps split the structure map of the field. -/
theorem rationalPoint_interpolation [Algebra k A] {κ : Type*} [Finite κ]
    (x : κ → A →ₐ[k] k) (distinct : Function.Injective x) (values : κ → k) :
    ∃ a : A, ∀ i, x i a = values i := by
  let I (i : κ) := RingHom.ker (x i)
  have maximal (i : κ) : (I i).IsMaximal := RingHom.ker_isMaximal_of_surjective (x i)
    (fun c ↦ ⟨algebraMap k A c,(x i).commutes c⟩)
  have inj : Function.Injective I := by
    intro i j eq
    apply distinct
    ext a
    have van : a - algebraMap k A (x i a) ∈ I i := by
      change x i (a - algebraMap k A (x i a)) = 0
      simp
    rw [eq] at van
    change x j (a - algebraMap k A (x i a)) = 0 at van
    symm
    exact sub_eq_zero.mp (by simpa only [map_sub,AlgHom.commutes,Algebra.algebraMap_self, RingHom.id_apply] using van)
  obtain ⟨a,h⟩ := Ideal.exists_forall_sub_mem_ideal (I := I)
    (fun i j ne ↦ Ideal.isCoprime_iff_sup_eq.mpr ((maximal i).coprime_of_ne (maximal j) (inj.ne ne)))
    (fun i ↦ algebraMap k A (values i))
  refine ⟨a,fun i ↦ ?_⟩
  have eq : x i (a - algebraMap k A (values i)) = 0 := h i
  exact sub_eq_zero.mp (by simpa using eq)

/-- Prescribe values at any distinct rational points in the zero fibre of
`H` and divide by `H * h` without poles above infinity. Taking `H = h` gives
double poles at simple zeros of `h`. Taking `H = (X - C c) * h` allows an
additional simple pole over `c` and values zero at the other points over `c`. -/
theorem exists_interpolating_numerator [Algebra k A] (b : Basis ι k[X] A) (e : A →+* F) (t : F)
    (base : ∀ g : k[X], e (algebraMap k[X] A g) = g.aeval t)
    (v : ν → Valuation F Γ) [∀ j, (v j).IsTrivialOn k] (pole : ∀ j, 1 < v j t) :
    ∃ N : ℕ, ∀ H h : k[X], H.Monic → h.Monic → N ≤ h.natDegree →
      ∀ {κ : Type*} [Finite κ] (x : κ → A →ₐ[k] k), Function.Injective x →
        (∀ i, x i (algebraMap k[X] A H) = 0) → ∀ values : κ → k,
          ∃ r : A, (∀ i, x i r = values i) ∧ ∀ j, v j (e r / (H.aeval t * h.aeval t)) ≤ 1 := by
  obtain ⟨N,regular⟩ := exists_regular_representative b e t base v pole
  refine ⟨N,fun H h monicH monic large κ _ x distinct zero values ↦ ?_⟩
  obtain ⟨a,atPoints⟩ := rationalPoint_interpolation x distinct values
  obtain ⟨r,⟨s,congruent⟩,atInfinity⟩ := regular H h monicH monic large a
  refine ⟨r,fun i ↦ ?_,atInfinity⟩
  have eq := congrArg (x i) congruent
  symm
  exact sub_eq_zero.mp (by simpa only [map_sub,map_mul,zero i,zero_mul,atPoints] using eq)

end DimensionGrowth.CurveInterpolation
