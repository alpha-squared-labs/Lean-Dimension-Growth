/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreFreeCoordinateCount
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.AmbientProjectionHilbert
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicPencilCharts
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! A pair of coprime accessible Segre quadrics gives an irreducible
five-variable section of the cubic obtained by taking differences. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k]

/-- The bilinear output with coefficients `a` in the Segre coordinates. -/
@[expose] def segreFreeQuadric (a : Vec k 4) : Poly k 4 :=
  C (a 0)*X 0*X 2 + C (a 1)*X 0*X 3 + C (a 2)*X 1*X 2 + C (a 3)*X 1*X 3

theorem segreFreeQuadric_eval (a z : Vec k 4) :
    eval z (segreFreeQuadric a) = dot a (segreFourValues z) := by
  simp [segreFreeQuadric,dot,segreFourValues,Fin.sum_univ_four]
  ring

/-- At least one normal variable is relatively prime to any nonzero
Segre output. Each of its four coefficients can be read at a point
with two vanishing normal coordinates. -/
private theorem variable_coprime {a : Vec k 4} (nonzero : a ≠ 0) :
    ∃ i : Fin 4, IsRelPrime (segreFreeQuadric a) (X i) := by
  obtain ⟨j,hj⟩ : ∃ j, a j ≠ 0 := by
    by_contra! all
    exact nonzero (funext all)
  have witness : ∃ i : Fin 4,∃ v : Vec k 4, v i = 0 ∧ eval v (segreFreeQuadric a) ≠ 0 := by
    fin_cases j
    · exact ⟨1,![1,0,1,0],rfl,by simpa [segreFreeQuadric] using hj⟩
    · exact ⟨1,![1,0,0,1],rfl,by simpa [segreFreeQuadric] using hj⟩
    · exact ⟨0,![0,1,1,0],rfl,by simpa [segreFreeQuadric] using hj⟩
    · exact ⟨0,![0,1,0,1],rfl,by simpa [segreFreeQuadric] using hj⟩
  obtain ⟨i,v,zero,hit⟩ := witness
  apply Exists.intro i
  apply IsRelPrime.symm
  apply (prime_X (R := k) (i := i)).irreducible.isRelPrime_iff_not_dvd.mpr
  rintro ⟨g,hg⟩
  exact hit (by rw [hg,map_mul,eval_X,zero,zero_mul])

namespace SegreFreeCoordinateFrame
variable {K : Type} [Field K] {n : ℕ} {F : Poly K n}

/-- Comparing to a pure cubic can be checked by finding two relatively prime
four-variable quadrics in the image of the original coordinate directions. -/
@[expose] def coprimeOutputs (D : SegreFreeCoordinateFrame F) : Prop :=
  ∃ a b : D.freeMap.range, a.val ≠ 0 ∧ IsRelPrime (segreFreeQuadric a.val) (segreFreeQuadric b.val)

theorem pure_irreducible_of_coprime (D : SegreFreeCoordinateFrame F) (hom : F.IsHomogeneous 3)
    (pair : D.coprimeOutputs) : Irreducible (geometric D.pure) := by
  obtain ⟨a,b,nonzero,coprime⟩ := pair
  obtain ⟨i,variablePrime⟩ := variable_coprime nonzero
  let q := segreFreeQuadric a.val
  let r := segreFreeQuadric b.val
  have nq : q ≠ 0 := by
    intro zero
    have vanish (v : Vec (Alg K) 4) : eval v q = 0 := zero ▸ map_zero _
    apply nonzero
    funext j
    fin_cases j
    · simpa [q,segreFreeQuadric] using vanish ![1,0,1,0]
    · simpa [q,segreFreeQuadric] using vanish ![1,0,0,1]
    · simpa [q,segreFreeQuadric] using vanish ![0,1,1,0]
    · simpa [q,segreFreeQuadric] using vanish ![0,1,0,1]
  let k := Alg K
  let H : Poly k 5 := rename Fin.succ q*X 0 + rename Fin.succ (X i*r)
  have ir : Irreducible H := by
    apply (MulEquiv.irreducible_iff (finSuccEquiv k 4).toMulEquiv).mp
    change Irreducible (finSuccEquiv k 4 (rename Fin.succ q*X 0 + rename Fin.succ (X i*r)))
    rw [map_add,map_mul,finSuccEquiv_X_zero,projectionTail_rename,projectionTail_rename]
    exact Polynomial.irreducible_C_mul_X_add_C nq (variablePrime.mul_right coprime)
  obtain ⟨L,onto,form⟩ := D.pure_rangeModel
  obtain ⟨R,inv⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  let tail : Vec k 5 →ₗ[k] Vec k 4 := LinearMap.pi (fun j ↦ LinearMap.proj j.succ)
  let s (j : Fin 5) : Vec k 5 →ₗ[k] k := LinearMap.proj j
  let T := ((s 0).smulRight a + (s i.succ).smulRight b).prod tail
  let J := R.comp T
  have eq : linearPullback J (geometric D.pure) = H := MvPolynomial.funext fun x ↦ by
    have lj : L (J x) = T x := LinearMap.congr_fun inv _
    rw [eval_linearPullback,form,lj]
    change dot (x 0 • a.val + x i.succ • b.val) (segreFourValues (x ∘ Fin.succ)) = eval x H
    simp only [H,map_add,map_mul,eval_X,eval_rename,q,r,segreFreeQuadric_eval,dot,Fin.sum_univ_four,Function.comp_apply,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have h : D.pure.IsHomogeneous 3 := hom.sub (homogeneous_linearPullback _ hom)
  exact cubic_irreducible_of_linearSection J (h.map _) (eq ▸ ir)

end SegreFreeCoordinateFrame

/-- Two relatively prime free outputs suffice at every height, including
when the remaining normal coordinates mix all the complementary entries. -/
theorem freeCoordinateSegreFibre_coprimeCount (K : Type) [Field K] [NumberField K] (n : ℕ) (hn : 4 ≤ n)
    (det : sharp K n (fun F _ ↦ determinantSection (geometric F) 1))
    (low : withEpsilon K n (fun F _ ↦ effective F ≤ 7)) :
    withEpsilon K n (fun F _ ↦ ∃ D : SegreFreeCoordinateFrame F,D.coprimeOutputs) := by
  have four := (freeCoordinateSegreFibre_sharp K n hn det).withEpsilon
  have rest := freeCoordinateSegreFibre_lowRank K n hn low
  apply (four.union rest).monoFamily
  rintro F B geo ⟨D,pair⟩
  by_cases sur : Function.Surjective D.freeMap
  · exact Or.inl ⟨D,sur⟩
  have small := Submodule.finrank_lt (mt LinearMap.range_eq_top.mp sur)
  rw [finrank_fin_fun] at small
  exact Or.inr ⟨D,by omega,D.pure_irreducible_of_coprime geo.1 pair⟩

end DimensionGrowth
