/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Scrolls.AmbientScrollPresentations
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! A relation among the entries of an irreducible binary determinant
defines an invertible normal. A determinant-one row operation then
makes that block symmetric while preserving the distinguished minor,
the third column, and the ideals on the original scroll charts. -/

public noncomputable section
open Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n : ℕ}

private theorem quadric_noLinearProduct {Q : Poly k n} (hom : Q.IsHomogeneous 2)
    (irr : Irreducible Q) {u : k} (nu : u≠0) {A B : Poly k n}
    (ha : A.IsHomogeneous 1) (hb : B.IsHomogeneous 1) (eq : C u*Q=A*B) : False := by
  have ne : A*B≠0 := eq ▸ mul_ne_zero (C_ne_zero.mpr nu) irr.ne_zero
  have small {P : Poly k n} (h : P.IsHomogeneous 1) (np : P≠0) : ¬Q∣P := by
    intro dv
    have deg := totalDegree_le_of_dvd_of_isDomain dv np
    rw [hom.totalDegree irr.ne_zero,h.totalDegree np] at deg
    omega
  have divides : Q∣A*B := eq ▸ dvd_mul_left Q (C u)
  exact (irr.prime.dvd_or_dvd divides).elim (small ha (left_ne_zero_of_mul ne)) (small hb (right_ne_zero_of_mul ne))

/-- If the determinant of a matrix of four linear forms is an
irreducible quadric, every nonzero relation on its entries has an
invertible two-by-two coefficient matrix. -/
theorem scrollRelation_invertible {Q a b c d : Poly k n} (hom : Q.IsHomogeneous 2)
    (irr : Irreducible Q) (qa : a.IsHomogeneous 1) (qb : b.IsHomogeneous 1)
    (qc : c.IsHomogeneous 1) (qd : d.IsHomogeneous 1) (det : Q=a*d-b*c)
    (u v w z : k) (nonzero : u≠0 ∨ v≠0 ∨ w≠0 ∨ z≠0)
    (relation : C u*a+C v*b+C w*c+C z*d=0) : u*z-v*w≠0 := by
  intro singular
  have normal : C u*C z-C v*C w=(0 : Poly k n) := by rw [←map_mul,←map_mul,←map_sub,singular,map_zero]
  by_cases hu : u=0
  · subst u
    by_cases hv : v=0
    · subst v
      by_cases zero : w=0
      · subst w
        have nz : z≠0 := by simpa using nonzero
        have dz : d=0 := (mul_eq_zero.mp (by simpa using relation : C z*d=0)).resolve_left (C_ne_zero.mpr nz)
        apply quadric_noLinearProduct hom irr one_ne_zero qb.neg qc
        rw [map_one,one_mul,det,dz]
        ring
      · apply quadric_noLinearProduct hom irr zero ((qa.C_mul w).add (qb.C_mul z)) qd
        rw [det]
        simp only [map_zero,zero_mul,zero_add] at relation
        linear_combination -b*relation
    · have hw : w=0 := (mul_eq_zero.mp (by simpa using singular : v*w=0)).resolve_left hv
      subst w
      apply quadric_noLinearProduct hom irr hv ((qa.C_mul v).add (qc.C_mul z)) qd
      rw [det]
      simp only [map_zero,zero_mul,zero_add,add_zero] at relation
      linear_combination -c*relation
  · apply quadric_noLinearProduct hom irr (pow_ne_zero 2 hu)
      ((qb.C_mul u).add (qd.C_mul w)) ((qc.C_mul u).add (qd.C_mul v)).neg
    rw [map_pow,det]
    linear_combination C u*d*relation - d^2*normal

namespace ScrollMinorPresentation

variable {J : Ideal (Poly k n)} {Q : Poly k n}

/-- Multiply the entire presentation on the left by a determinant-one
matrix. All three minors, and the common localization masks, are preserved. -/
def changeRows (M : ScrollMinorPresentation J Q) (u v w z : k) (unit : u*z-v*w=1) :
    ScrollMinorPresentation J Q := by
  let b := M.topRow
  let d := M.bottomRow
  let b' (j : Fin 3) := C u*b j+C v*d j
  let d' (j : Fin 3) := C w*b j+C z*d j
  have det : C u*C z-C v*C w=(1 : Poly k n) := by rw [←map_mul,←map_mul,←map_sub,unit,map_one]
  have minor (i j) : b' i*d' j-b' j*d' i=b i*d j-b j*d i := by
    dsimp only [b',d']
    linear_combination (b i*d j-b j*d i)*det
  refine ⟨b',d',fun j ↦ ((M.top_hom j).C_mul u).add ((M.bottom_hom j).C_mul v),
    fun j ↦ ((M.top_hom j).C_mul w).add ((M.bottom_hom j).C_mul z),
    M.firstMinor.trans (minor 0 1).symm,fun U mask ↦ ?_⟩
  have eq : ScrollBlocks.rowMinors b' d'=ScrollBlocks.rowMinors b d := by
    unfold ScrollBlocks.rowMinors
    simp only [minor]
  rw [eq]
  apply M.charts U
  apply (Ideal.span_le.mpr ?_) mask
  let B := Ideal.span (Set.range M.topRow ∪ Set.range M.bottomRow)
  have left (j) : b j∈B := Ideal.subset_span (Or.inl (Set.mem_range_self j))
  have right (j) : d j∈B := Ideal.subset_span (Or.inr (Set.mem_range_self j))
  rintro _ (⟨j,rfl⟩ | ⟨j,rfl⟩)
  · exact B.add_mem (B.mul_mem_left _ (left j)) (B.mul_mem_left _ (right j))
  · exact B.add_mem (B.mul_mem_left _ (left j)) (B.mul_mem_left _ (right j))

/-- An arbitrary nonzero linear relation on the first four entries
symmetrizes the distinguished block over the algebraic closure. -/
theorem symmetric_of_relation [IsAlgClosed k] (M : ScrollMinorPresentation J Q)
    (hom : Q.IsHomogeneous 2) (irr : Irreducible Q) (u v w z : k)
    (nz : u≠0 ∨ v≠0 ∨ w≠0 ∨ z≠0)
    (rel : C u*M.topRow 0+C v*M.topRow 1+C w*M.bottomRow 0+C z*M.bottomRow 1=0) :
    ∃ N : ScrollMinorPresentation J Q, N.topRow 1=N.bottomRow 0 := by
  have det := scrollRelation_invertible hom irr (M.top_hom 0) (M.top_hom 1) (M.bottom_hom 0) (M.bottom_hom 1)
    M.firstMinor u v w z nz rel
  obtain ⟨r,root⟩ := IsAlgClosed.exists_pow_nat_eq (u*z-v*w)⁻¹ (by decide : 0<2)
  have unit : (r*v)*(-r*w)-(r*z)*(-r*u)=1 := by
    calc _ = r^2*(u*z-v*w) := by ring
         _ = 1 := by rw [root,inv_mul_cancel₀ det]
  refine ⟨M.changeRows (r*v) (r*z) (-r*u) (-r*w) unit,?_⟩
  change C (r*v)*M.topRow 1+C (r*z)*M.bottomRow 1=C (-r*u)*M.topRow 0+C (-r*w)*M.bottomRow 0
  simp only [map_mul,map_neg]
  linear_combination C r*rel

end ScrollMinorPresentation
end DimensionGrowth
