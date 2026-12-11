/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.QuotientBoxIntersection
import DimensionGrowth.Proofs.Algebra.Polynomials.LeadingForm
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Coprime.Lemmas
import TauCeti.Algebra.MvPolynomial.Units

/-! Lifting the ternary Veronese coordinates from a linear section. The
section fixes both the square classes of the diagonal quadrics and the
signs of all mixed products over the given characteristic-zero field. -/

public noncomputable section
open MvPolynomial Matrix Module
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

private theorem fullDegreeSection_relPrime {m d : ℕ} (E : Vec k m →ₗ[k] Vec k n)
    (A B : Poly k n) (hom : A.IsHomogeneous d) (nz : linearPullback E A≠0)
    (rel : IsRelPrime (linearPullback E A) (linearPullback E B)) : IsRelPrime A B := by
  let φ := linearPullback E
  rintro D ⟨P,hP⟩ hB
  have product : D*P≠0 := fun z ↦ nz (by rw [hP,z,map_zero])
  have value : φ D*φ P≠0 := fun z ↦ nz (by change φ A=0; rwa [hP,map_mul])
  have unit := rel (map_dvd φ ⟨P,hP⟩) (map_dvd φ hB)
  have upstairs := hom.totalDegree (hP ▸ product)
  have downstairs := (homogeneous_linearPullback E hom).totalDegree nz
  change (φ A).totalDegree=d at downstairs
  rw [hP,totalDegree_mul_of_isDomain (left_ne_zero_of_mul product) (right_ne_zero_of_mul product)] at upstairs
  rw [hP,map_mul,totalDegree_mul_of_isDomain (left_ne_zero_of_mul value) (right_ne_zero_of_mul value)] at downstairs
  have equality := (isUnit_iff_totalDegree_eq_zero (left_ne_zero_of_mul value)).mp unit
  have le : (φ P).totalDegree≤P.totalDegree := linearPullback_totalDegree_le E P
  exact (isUnit_iff_totalDegree_eq_zero (left_ne_zero_of_mul product)).mpr (by omega)

private theorem sectionSquare_linearRoot (E : Vec k 3 →ₗ[k] Vec k n)
    (A B H : Poly k n) (hom : A.IsHomogeneous 2) (i j : Fin 3) (apart : i≠j)
    (sa : linearPullback E A=X i^2) (sb : linearPullback E B=X j^2) (square : A*B=H^2) :
    ∃ L : Poly k n, L.IsHomogeneous 1 ∧ L^2=A ∧ linearPullback E L=X i := by
  classical
  let φ := linearPullback E
  have nz : φ A≠0 := sa ▸ pow_ne_zero _ (X_ne_zero i)
  have nA : A≠0 := fun h ↦ nz (h ▸ map_zero _)
  have xy : IsRelPrime (X i : Poly k 3) (X j) := (prime_X (R:=k) (i:=i)).irreducible.isRelPrime_iff_not_dvd.mpr
    (fun h ↦ apart (X_dvd_X.mp h))
  let _ := UniqueFactorizationMonoid.toGCDMonoid (Poly k n)
  have rel := fullDegreeSection_relPrime E A B hom nz (by rw [sa,sb]; exact xy.pow)
  obtain ⟨D,u,hu⟩ := exists_associated_pow_of_mul_eq_pow (gcd_isUnit_iff_isRelPrime.mpr rel) square
  obtain ⟨c,_,unit⟩ := isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  have eq : A=D^2*C c := by rw [←unit]; exact hu.symm
  let w : Vec k n := E (Pi.single i 1)
  have witness : eval w A=1 := by
    rw [show eval w A=eval (Pi.single i 1) (φ A) from (eval_linearPullback ..).symm,sa]
    simp
  let b := eval w D
  have coeff : b^2*c=1 := by simpa only [eq,map_pow,map_mul,eval_C,b] using witness
  have nb : b≠0 := fun h ↦ (zero_ne_one : (0:k)≠1) (by simpa [h] using coeff)
  have scalar : b⁻¹^2=c := by
    apply mul_left_cancel₀ (pow_ne_zero 2 nb)
    rw [coeff,←mul_pow,mul_inv_cancel₀ nb,one_pow]
  let G := C b⁻¹*D
  have sq : G^2=A := by rw [eq,show G=_ from rfl,mul_pow,←map_pow,scalar,mul_comm]
  have ng : G≠0 := fun h ↦ nA (by rw [←sq,h,zero_pow (by decide : 2≠0)])
  have dg := totalDegree_mul_of_isDomain ng ng
  rw [←pow_two,sq,hom.totalDegree nA] at dg
  obtain ⟨a,_,lin⟩ := affine_linear_of_degree_one G (show G.totalDegree=1 by omega)
  have org : (eval 0 G)^2=0 := by
    rw [←map_pow,sq,eval_zero]
    exact hom.coeff_eq_zero (by simp)
  have zero : G.coeff 0=0 := by simpa [eval_zero,constantCoeff_eq] using org
  have gh : G.IsHomogeneous 1 := by
    rw [lin,zero,map_zero,zero_add]
    exact (homogeneousSubmodule (Fin n) k 1).sum_mem fun h _ ↦ (isHomogeneous_X k h).C_mul _
  have signed : (φ G)^2=(X i)^2 := by rw [←map_pow,sq,sa]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp signed with plus | minus
  · exact ⟨G,gh,sq,plus⟩
  · exact ⟨-G,(homogeneousSubmodule (Fin n) k 1).neg_mem gh,by rw [neg_sq,sq],by change φ (-G)=_; rw [map_neg,minus,neg_neg]⟩

/-- A symmetric array of quadrics satisfying the square relations, whose
linear section consists of the six coordinate products, consists of the
same products of three linear forms on the entire source. -/
theorem veroneseSection_linearProducts [CharZero k] (E : Vec k 3 →ₗ[k] Vec k n)
    (A : Fin 3 → Fin 3 → Poly k n) (hom : ∀ i,(A i i).IsHomogeneous 2)
    (sectionEq : ∀ i j,linearPullback E (A i j)=X i*X j)
    (quadrics : ∀ i j,(A i j)^2=A i i*A j j) :
    ∃ L : Vec k n →ₗ[k] Vec k 3, (∀ t,L (E t)=t) ∧ ∀ x i j,eval x (A i j)=L x i*L x j := by
  classical
  have diagonal (i : Fin 3) : ∃ U : Poly k n, U.IsHomogeneous 1 ∧ U^2=A i i ∧ linearPullback E U=X i := by
    obtain ⟨j,diff⟩ := exists_ne i
    exact sectionSquare_linearRoot E _ _ _ (hom i) i j diff.symm
      (by rw [pow_two,sectionEq]) (by rw [pow_two,sectionEq]) (quadrics i j).symm
  choose U lin sq sectionU using diagonal
  have products (i j) : A i j=U i*U j := by
    have squares : (A i j)^2=(U i*U j)^2 := by rw [mul_pow,sq,sq,quadrics]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp squares with correct | neg
    · exact correct
    · have test := congrArg (linearPullback E) neg
      rw [sectionEq,map_neg,map_mul,sectionU,sectionU] at test
      have zero : (2:Poly k 3)*(X i*X j)=0 := by linear_combination test
      exact ((mul_ne_zero (by norm_num) (mul_ne_zero (X_ne_zero i) (X_ne_zero j))) zero).elim
  choose a ha using fun i ↦ homogeneous_one (lin i)
  let L := LinearMap.pi fun i ↦ dotProductEquiv k _ (a i)
  have value (x i) : eval x (U i)=L x i := by simp [ha,L,linForm,dotProduct]
  refine ⟨L,fun t ↦ funext fun i ↦ ?_,fun x i j ↦ by rw [products,map_mul,value,value]⟩
  rw [←value,←eval_linearPullback,sectionU,eval_X]

end DimensionGrowth
