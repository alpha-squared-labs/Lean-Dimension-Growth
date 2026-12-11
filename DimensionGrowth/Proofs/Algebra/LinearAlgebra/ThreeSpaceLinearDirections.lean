/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldParameterCharts
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! Linear families in the normalized Plücker chart. Every direction
matrix has zero two-row minors. Factoring a nonzero linear entry in the
parameter polynomial ring gives the two possible common factors. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k]

/-- Replacing two distinct pivot columns in their original slots reads a
two-row minor with the displayed sign, without permuting the pivot rows. -/
theorem threeSpaceMinorVector_double (e : ThreeSpacePivot) (i h : Fin 4) (j l : Fin 5) (ne : i ≠ h) :
    ∃ m : Fin 6561, ∀ W : Vec k 20, threeSpaceMinorVector e W m =
      entryMatrix W i j * entryMatrix W h l - entryMatrix W i l * entryMatrix W h j := by
  let c (x : Fin 4) := if x = i then e (.inr j) else if x = h then e (.inr l) else e (.inl x)
  refine ⟨finFunctionFinEquiv c, fun W ↦ ?_⟩
  let I : Matrix (Fin 4) (Fin 4) k := 1
  let A : Matrix (Fin 4) (Fin 2) k := Matrix.of fun x ↦ ![entryMatrix W x j - I x i, entryMatrix W x l - I x h]
  let B : Matrix (Fin 2) (Fin 4) k := Matrix.of ![I i,I h]
  have frame : threeSpaceMinorVector e W (finFunctionFinEquiv c) = (1+A*B).det := by
    unfold threeSpaceMinorVector
    simp only [Function.comp_apply, Equiv.symm_apply_apply, grassmannChartMinors, rowMinor]
    apply congrArg det
    ext u x
    by_cases xi : x = i
    · subst x
      simp [A,B,I,c,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_two,Ne.symm ne]
    · by_cases xh : x = h
      · subst x
        simp [A,B,I,c,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_two,ne,Ne.symm ne]
      · simp [A,B,I,c,xi,xh,Ne.symm xi,Ne.symm xh,Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_two]
  have small : 1+B*A = !![entryMatrix W i j, entryMatrix W i l; entryMatrix W h j, entryMatrix W h l] := by
    ext u v
    change (1 : Matrix (Fin 2) (Fin 2) k) u v + ∑ x, B u x * A x v = _
    fin_cases u <;> fin_cases v <;>
      simp [A,B,I,Matrix.one_apply,ite_mul,ne,Ne.symm ne]
  rw [frame, Matrix.det_one_add_mul_comm, small, Matrix.det_fin_two]
  rfl

/-- Taking the second difference of each minor on the line at t, -t and zero
forces every two-row minor of its linear matrix increment to vanish. -/
theorem threeSpaceLinear_minors [CharZero k] (e : ThreeSpacePivot) (W : Vec k 20)
    (A : Vec k 4 →ₗ[k] Vec k 20) (z : Vec k 6561) (T : Vec k 4 →ₗ[k] Vec k 6561)
    (line : ∀ t, threeSpaceMinorVector e (W+A t) = z+T t) (t : Vec k 4) (i h : Fin 4) (j l : Fin 5) :
    entryMatrix (A t) i j * entryMatrix (A t) h l = entryMatrix (A t) i l * entryMatrix (A t) h j := by
  by_cases eq : i = h
  · simp [eq,mul_comm]
  obtain ⟨m,read⟩ := threeSpaceMinorVector_double (k := k) e i h j l eq
  have value (x) := (read (W+A x)).symm.trans (congrFun (line x) m)
  have twice : 2*(entryMatrix (A t) i j*entryMatrix (A t) h l -
      entryMatrix (A t) i l*entryMatrix (A t) h j) = 0 := by
    have u := value t
    have v := value (-t)
    have w := value 0
    simp only [map_neg, map_zero, add_zero, entryMatrix, Matrix.of_apply, Pi.add_apply, Pi.neg_apply,
      Pi.zero_apply] at u v w ⊢
    linear_combination u + v - 2*w
  exact sub_eq_zero.mp ((mul_eq_zero.mp twice).resolve_left (by norm_num))

private theorem scalar_of_linear_divisor {n : ℕ} {a b : Poly k n} (one : a.totalDegree = 1)
    (na : a ≠ 0) (bnd : b.totalDegree ≤ 1) (dvd : a ∣ b) : ∃ c : k, b = C c * a := by
  obtain ⟨q,rfl⟩ := dvd
  by_cases zero : q = 0
  · exact ⟨0,by simp [zero]⟩
  rw [totalDegree_mul_of_isDomain na zero,one] at bnd
  obtain eq := totalDegree_eq_zero_iff_eq_C.mp (show q.totalDegree = 0 by omega)
  exact ⟨_,by rw [← eq,mul_comm]⟩

/-- A linear family of rank-at-most-one matrices has a common factor on one
side. The other factor depends linearly and injectively on the parameters. -/
theorem threeSpaceLinear_commonFactor [Infinite k] (A : Vec k 4 →ₗ[k] Vec k 20) (inj : Function.Injective A)
    (minors : ∀ (t : Vec k 4) (i h : Fin 4) (j l : Fin 5), entryMatrix (A t) i j * entryMatrix (A t) h l =
      entryMatrix (A t) i l * entryMatrix (A t) h j) :
    (∃ (u : Vec k 4) (V : Vec k 4 →ₗ[k] Vec k 5), u ≠ 0 ∧ Function.Injective V ∧
      ∀ (t : Vec k 4) (i : Fin 4) (j : Fin 5), entryMatrix (A t) i j = u i * V t j) ∨
    (∃ (U : Vec k 4 →ₗ[k] Vec k 4) (v : Vec k 5), Function.Surjective U ∧ v ≠ 0 ∧
      ∀ (t : Vec k 4) (i : Fin 4) (j : Fin 5), entryMatrix (A t) i j = U t i * v j) := by
  classical
  let f (i : Fin 4) (j : Fin 5) := (LinearMap.proj (finProdFinEquiv (i,j)) : Vec k 20 →ₗ[k] k).comp A
  let G (i : Fin 4) (j : Fin 5) := functionalPolynomial (f i j)
  have val (t i j) : eval t (G i j) = entryMatrix (A t) i j := eval_functionalPolynomial _ _
  obtain ⟨h,l,nonzero⟩ : ∃ h l, G h l ≠ 0 := by
    by_contra! zero
    have az : A (Pi.single 0 1) = A 0 := by
      rw [map_zero]
      funext m
      obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv : Fin 4 × Fin 5 ≃ Fin 20).surjective m
      exact (val (Pi.single 0 1) i j).symm.trans ((congrArg (eval _) (zero i j)).trans (map_zero _))
    exact one_ne_zero (by simpa using congrFun (inj az) 0 : (1:k) = 0)
  have det (i j) : G h l * G i j = G i l * G h j := by
    apply MvPolynomial.funext
    intro t
    simpa only [map_mul,val,mul_comm] using minors t h i l j
  have deg := (functionalPolynomial_hom (f h l)).totalDegree nonzero
  have prime : Prime (G h l) := (irreducible_of_totalDegree_eq_one deg (by
    intro c hc; apply isUnit_iff_ne_zero.mpr
    rintro rfl; exact nonzero (MvPolynomial.ext _ 0 fun j ↦ by simpa using hc j))).prime
  have factors (i j) : G h l ∣ G i l ∨ G h l ∣ G h j :=
    prime.dvd_or_dvd ⟨G i j,(det i j).symm⟩
  have recover {t s : Vec k 4} (eq : ∀ (i : Fin 4) (j : Fin 5), entryMatrix (A t) i j = entryMatrix (A s) i j) : t = s := by
    apply inj
    funext m
    obtain ⟨⟨i,j⟩,rfl⟩ := (finProdFinEquiv : Fin 4 × Fin 5 ≃ Fin 20).surjective m
    exact eq i j
  by_cases fixed : ∀ i, G h l ∣ G i l
  · choose u hu using fun i ↦ scalar_of_linear_divisor deg nonzero (functionalPolynomial_hom (f i l)).totalDegree_le (fixed i)
    change ∀ i, G i l = C (u i)*G h l at hu
    let V := LinearMap.pi (fun j ↦ f h j)
    have form (t i j) : entryMatrix (A t) i j = u i * V t j := by
      have eq : G i j = C (u i) * G h j := mul_left_cancel₀ nonzero (by rw [det,hu]; ring)
      simpa only [V,f,LinearMap.pi_apply,LinearMap.comp_apply,LinearMap.proj_apply,entryMatrix,Matrix.of_apply,map_mul,eval_C,val] using congrArg (eval t) eq
    refine Or.inl ⟨u,V,?_,fun t s eq ↦ recover fun i j ↦ by rw [form,form,eq],form⟩
    intro zero
    exact nonzero (by simpa [zero] using hu h)
  · obtain ⟨i,nd⟩ := not_forall.mp fixed
    choose v hv using fun j ↦ scalar_of_linear_divisor deg nonzero (functionalPolynomial_hom (f h j)).totalDegree_le
      ((factors i j).resolve_left nd)
    change ∀ j, G h j = C (v j)*G h l at hv
    let U := LinearMap.pi (fun a ↦ f a l)
    have form (t i j) : entryMatrix (A t) i j = U t i * v j := by
      have eq : G i j = G i l * C (v j) := mul_left_cancel₀ nonzero (by rw [det,hv]; ring)
      simpa only [U,f,LinearMap.pi_apply,LinearMap.comp_apply,LinearMap.proj_apply,entryMatrix,Matrix.of_apply,map_mul,eval_C,val] using congrArg (eval t) eq
    have iu : Function.Injective U := fun t s eq ↦ recover fun i j ↦ by rw [form,form,eq]
    refine Or.inr ⟨U,v,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp iu,?_,form⟩
    intro zero
    exact nonzero (by simpa [zero] using hv l)

end DimensionGrowth
