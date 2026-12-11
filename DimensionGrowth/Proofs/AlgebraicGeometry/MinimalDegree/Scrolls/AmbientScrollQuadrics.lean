/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.AmbientScrollThreeColumns
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricsThroughSpanningCone
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The three minor quadrics of a cubic scroll are independent in its
original embedding. They exhaust its quadrics and a specified nonzero
quadric is a determinant of two column combinations. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.ScrollBlocks

variable {k : Type} [Field k] {r n : ℕ} {a : Fin r → ℕ}
variable (L : Vec k n ≃ₗ[k] ((i : Fin r) → Fin (a i+1) → k))
variable (e : Fin 3 ≃ Column a)

def threeMinors : Fin 3 → Poly k n :=
  ![minor a L (e 0) (e 1), minor a L (e 0) (e 2), minor a L (e 1) (e 2)]

private def parameterRow (i : Fin r) (t : k) (h : Fin 3) : k :=
  if (e h).1=i then t^(e h).2.val else 0

private theorem column_ext {c d : Column a} (hi : c.1=d.1) (hj : c.2.val=d.2.val) : c=d := by
  obtain ⟨i,b⟩ := c
  obtain ⟨j,d⟩ := d
  cases hi
  exact congrArg (Sigma.mk i) (Fin.ext hj)

/-- One may omit any prescribed base parameter and still separate the
coefficients of every block, including repeated block lengths. -/
private theorem row_separates [Infinite k] (w : Vec k 3) (avoid : k)
    (van : ∀ i t, t≠avoid → parameterRow e i t ⬝ᵥ w=0) : w=0 := by
  classical
  funext j
  let i := (e j).1
  let p : Polynomial k := ∑ h : Fin 3, if (e h).1=i then Polynomial.monomial (e h).2.val (w h) else 0
  have zero : p=0 := by
    have prod : (Polynomial.X-Polynomial.C avoid)*p=0 := by
      apply Polynomial.funext
      intro t
      rw [Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_zero]
      by_cases eq : t=avoid
      · simp [eq]
      have value : p.eval t=parameterRow e i t ⬝ᵥ w := by
        rw [show p= _ from rfl,Polynomial.eval_finsetSum]
        apply Finset.sum_congr rfl
        intro h _
        by_cases block : (e h).1=i <;> simp [block,parameterRow,Polynomial.eval_monomial,mul_comm]
      rw [value,van i t eq,mul_zero]
    exact (mul_eq_zero.mp prod).resolve_left (Polynomial.X_sub_C_ne_zero avoid)
  have coeff := congrArg (fun f : Polynomial k ↦ f.coeff (e j).2.val) zero
  change w j=0
  rw [show p= _ from rfl,Polynomial.finsetSum_coeff,Polynomial.coeff_zero,Finset.sum_eq_single j] at coeff
  · simpa [i,Polynomial.coeff_monomial] using coeff
  · intro h _ diff
    by_cases block : (e h).1=i
    · have deg : (e h).2.val ≠ (e j).2.val := fun eq ↦ diff (e.injective (column_ext block eq))
      simp [block,Polynomial.coeff_monomial,Ne.symm deg]
    · simp [block]
  · simp

private def alternatingMatrix (v : Vec k 3) : Mat k 3 :=
  !![0,v 0,v 1; -v 0,0,v 2; -v 1,-v 2,0]

private theorem alternating_value (v x y : Vec k 3) :
    x ⬝ᵥ (alternatingMatrix v *ᵥ y) =
      v 0*(x 0*y 1-x 1*y 0)+v 1*(x 0*y 2-x 2*y 0)+v 2*(x 1*y 2-x 2*y 1) := by
  simp [alternatingMatrix,dotProduct,mulVec,Fin.sum_univ_three]
  ring

/-- Evaluate the putative relation at a sum of points in two scroll
fibres. The row determinant is their parameter difference times an
alternating form on the separate fibre vectors. -/
theorem threeMinors_independent [Infinite k] : LinearIndependent k (threeMinors L e) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro v relation
  let M := alternatingMatrix v
  let z (i : Fin r) (t : k) := L.symm (fun b j ↦ if b=i then t^j.val else 0)
  have upperValue (i t h) : eval (z i t) (upper a L (e h)) = parameterRow e i t h := by
    rw [upper,eval_entry]
    simp [z,parameterRow]
  have lowerValue (i t h) : eval (z i t) (lower a L (e h)) = t*parameterRow e i t h := by
    rw [lower,eval_entry]
    by_cases eq : (e h).1=i <;> simp [z,parameterRow,eq,pow_succ,mul_comm]
  have cross (i j : Fin r) (t s : k) (diff : t≠s) :
      parameterRow e i t ⬝ᵥ (M *ᵥ parameterRow e j s) = 0 := by
    have ev := congrArg (eval (z i t + z j s)) relation
    have evalUp (h) : eval (z i t + z j s) (upper a L (e h)) = parameterRow e i t h + parameterRow e j s h := by
      rw [←upperValue i t h,←upperValue j s h]
      simp only [upper,eval_entry,map_add,Pi.add_apply]
    have evalLo (h) : eval (z i t + z j s) (lower a L (e h)) = t*parameterRow e i t h + s*parameterRow e j s h := by
      rw [←lowerValue i t h,←lowerValue j s h]
      simp only [lower,eval_entry,map_add,Pi.add_apply]
    simp only [Fin.sum_univ_three,show threeMinors L e 0 = minor a L (e 0) (e 1) from rfl,
      show threeMinors L e 1 = minor a L (e 0) (e 2) from rfl,
      show threeMinors L e 2 = minor a L (e 1) (e 2) from rfl,
      smul_eq_C_mul,minor,map_add,map_mul,map_sub,map_zero,eval_C,evalUp,evalLo] at ev
    change parameterRow e i t ⬝ᵥ (alternatingMatrix v *ᵥ parameterRow e j s) = _
    rw [alternating_value]
    refine (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr diff.symm)
    linear_combination ev
  have rows (j : Fin r) (s : k) : M *ᵥ parameterRow e j s=0 :=
    row_separates e _ s (fun i t ht ↦ cross i j t s ht)
  have Mzero (h : Fin 3) : M h=0 := row_separates e _ 0 (fun j s _ ↦ by
    rw [dotProduct_comm]
    exact congrFun (rows j s) h)
  intro i
  fin_cases i
  · exact congrFun (Mzero 0) 1
  · exact congrFun (Mzero 0) 2
  · exact congrFun (Mzero 1) 2

/-- In codimension two these three quadrics account for every quadratic
equation in the original variables. -/
theorem threeMinors_span [IsAlgClosed k] [CharZero k] {S : Set (Vec k n)}
    (repr : S=zeroLocus k (vanishingIdeal k (scrollParameters a L)))
    (cone : closedCone S) (prime : (vanishingIdeal k S).IsPrime)
    (spans : Submodule.span k S=⊤) (wide : 2≤n) (dim : affineDim S=↑(n-2)) :
    Submodule.span k (Set.range (threeMinors L e)) = coneQuadrics S := by
  have member (c d : Column a) : minor a L c d ∈ coneQuadrics S := by
    have hu (c : Column a) : (upper a L c).IsHomogeneous 1 := functionalPolynomial_hom _
    have hl (c : Column a) : (lower a L c).IsHomogeneous 1 := functionalPolynomial_hom _
    refine ⟨((hu c).mul (hl d)).sub ((hu d).mul (hl c)),fun x hx ↦ ?_⟩
    exact (repr ▸ hx) _ (minorIdeal_le a L (minor_mem a L c d))
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i <;> apply member
  · rw [finrank_span_eq_card (threeMinors_independent L e),Fintype.card_fin]
    exact quadraticIdealOfSpan_bound.1 k n 2 S cone prime spans wide dim

private theorem columnChange (u v w : k) (nonzero : u≠0 ∨ v≠0 ∨ w≠0) :
    ∃ T : Mat k 3, IsUnit T ∧ T 0 0*T 1 1-T 1 0*T 0 1=u ∧
      T 0 0*T 2 1-T 2 0*T 0 1=v ∧ T 1 0*T 2 1-T 2 0*T 1 1=w := by
  by_cases hu : u=0
  · by_cases hv : v=0
    · have hw : w≠0 := by simpa [hu,hv] using nonzero
      exact ⟨!![0,0,1; w,0,0; 0,1,0],by simp [Matrix.isUnit_iff_isUnit_det,Matrix.det_fin_three,hw,hu,hv]⟩
    · exact ⟨!![v,0,0; w,0,1; 0,1,0],by simp [Matrix.isUnit_iff_isUnit_det,Matrix.det_fin_three,hv,hu]⟩
  · refine ⟨!![1,0,0; 0,u,0; -(w/u),v,1],?_⟩
    simp [Matrix.isUnit_iff_isUnit_det,Matrix.det_fin_three,hu]

/-- A scalar column operation on a row of linear forms. -/
def changedRow (T : Mat k 3) (row : Fin 3 → Poly k n) (j : Fin 3) : Poly k n :=
  ∑ i, T i j • row i

private theorem changedMinor (T : Mat k 3) (b d : Fin 3 → Poly k n) :
    changedRow T b 0 * changedRow T d 1 - changedRow T b 1 * changedRow T d 0 =
      C (T 0 0*T 1 1-T 1 0*T 0 1) * (b 0*d 1-b 1*d 0) +
      C (T 0 0*T 2 1-T 2 0*T 0 1) * (b 0*d 2-b 2*d 0) +
      C (T 1 0*T 2 1-T 2 0*T 1 1) * (b 1*d 2-b 2*d 1) := by
  simp only [changedRow,Fin.sum_univ_three,smul_eq_C_mul,map_sub,map_mul]
  ring

/-- A given nonzero quadric through a spanning codimension-two scroll
is the determinant of the first two columns after a single invertible
column operation on its adjacent-coordinate matrix. -/
theorem distinguishedMinor [IsAlgClosed k] [CharZero k] {S : Set (Vec k n)}
    (model : scroll S) (cone : closedCone S) (prime : (vanishingIdeal k S).IsPrime)
    (spans : Submodule.span k S=⊤) (wide : 2≤n) (dim : affineDim S=↑(n-2))
    {Q : Poly k n} (hQ : Q.IsHomogeneous 2) (van : Q∈vanishingIdeal k S) (nz : Q≠0) :
    ∃ (r : ℕ) (a : Fin r → ℕ) (L : Vec k n ≃ₗ[k] ((i : Fin r) → Fin (a i+1) → k))
      (e : Fin 3 ≃ Column a) (T : Mat k 3),
      S=zeroLocus k (vanishingIdeal k (scrollParameters a L)) ∧ IsUnit T ∧
      let upperRow := changedRow T (fun j ↦ upper a L (e j))
      let lowerRow := changedRow T (fun j ↦ lower a L (e j))
      Q = upperRow 0*lowerRow 1 - upperRow 1*lowerRow 0 := by
  obtain ⟨r,a,L,repr⟩ := model
  change S=zeroLocus k (vanishingIdeal k (scrollParameters a L)) at repr
  let e : Fin 3 ≃ Column a := Fintype.equivOfCardEq ((Fintype.card_fin _).trans (codimTwo_threeColumns a L wide dim repr).symm)
  have member := (threeMinors_span L e repr cone prime spans wide dim).symm ▸ (show Q∈coneQuadrics S from ⟨hQ,van⟩)
  obtain ⟨u,comb⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp member
  have eq : C (u 0)*minor a L (e 0) (e 1)+C (u 1)*minor a L (e 0) (e 2)+
      C (u 2)*minor a L (e 1) (e 2)=Q := by
    simpa only [Fin.sum_univ_three,smul_eq_C_mul,
      show threeMinors L e 0=minor a L (e 0) (e 1) from rfl,
      show threeMinors L e 1=minor a L (e 0) (e 2) from rfl,
      show threeMinors L e 2=minor a L (e 1) (e 2) from rfl] using comb
  have nonzero : u 0≠0 ∨ u 1≠0 ∨ u 2≠0 := by
    by_contra! zero
    exact nz (by simpa only [zero.1,zero.2.1,zero.2.2,map_zero,zero_mul,add_zero] using eq.symm)
  obtain ⟨T,unit,first,second,third⟩ := columnChange _ _ _ nonzero
  refine ⟨r,a,L,e,T,repr,unit,?_⟩
  dsimp only
  rw [changedMinor,first,second,third]
  exact eq.symm

end DimensionGrowth.ScrollBlocks
