/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreFreeQuadrics
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricHyperplanes
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.SmoothConicFrames
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! Three independent accessible outputs automatically include a nonsingular
binary-by-binary coefficient matrix. At rank two the same determinant test
detects every pencil containing a nonsingular member. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k]

theorem segreFreeQuadric_hom (a : Vec k 4) : (segreFreeQuadric a).IsHomogeneous 2 := by
  have term (c : k) (i j : Fin 4) : (C c*X i*X j).IsHomogeneous 2 :=
    ((isHomogeneous_X k i).C_mul c).mul (isHomogeneous_X k j)
  exact (((term ..).add (term ..)).add (term ..)).add (term ..)

theorem segreFreeQuadric_irreducible {a : Vec k 4} (reg : a 0*a 3-a 1*a 2 ≠ 0) :
    Irreducible (segreFreeQuadric a) := by
  apply quadric_irreducible_of_smooth (by decide) _ (segreFreeQuadric_hom a)
  intro x hx
  have h0 := hx.2 0
  have h1 := hx.2 1
  have h2 := hx.2 2
  have h3 := hx.2 3
  simp [segreFreeQuadric,pderiv_X] at h0 h1 h2 h3
  funext j
  change x j = 0
  suffices zero : (a 0*a 3-a 1*a 2)*x j=0 from (mul_eq_zero.mp zero).resolve_left reg
  fin_cases j
  · change _*x 0=0
    linear_combination a 3*h2-a 2*h3
  · change _*x 1=0
    linear_combination a 0*h3-a 1*h2
  · change _*x 2=0
    linear_combination a 3*h0-a 1*h1
  · change _*x 3=0
    linear_combination a 0*h1-a 2*h0

/-- A vector space of binary-by-binary matrices with at least three dimensions
cannot lie in the irreducible determinant quadric. -/
theorem segreFreeOutput_exists_regular [IsAlgClosed k] [CharZero k] (V : Submodule k (Vec k 4))
    (large : 3 ≤ finrank k V) : ∃ a : V,a.val 0*a.val 3-a.val 1*a.val 2 ≠ 0 := by
  by_contra! zero
  let P := segreFreeQuadric (![0,1,-1,0] : Vec k 4)
  have irr : Irreducible P := segreFreeQuadric_irreducible (by norm_num)
  have van (a : Vec k 4) (mem : a∈V) : eval a P = 0 := by
    simpa [P,segreFreeQuadric,sub_eq_add_neg] using zero ⟨a,mem⟩
  have proper : V ≠ ⊤ := fun eq ↦ irr.ne_zero (MvPolynomial.funext fun a ↦
    (van a (eq ▸ trivial)).trans (map_zero _).symm)
  have less := Submodule.finrank_lt proper
  rw [finrank_fin_fun] at less
  have dim : finrank k V = 3 := by omega
  obtain ⟨L,one,prime,dvd,_⟩ := hyperplaneFactor (n:=3) V dim P van
  have back := (prime.irreducible.associated_of_dvd irr dvd).symm.dvd
  have le := totalDegree_le_of_dvd_of_isDomain back prime.ne_zero
  rw [(segreFreeQuadric_hom _).totalDegree irr.ne_zero,one] at le
  omega

/-- Divisibility by a nonzero Segre output forces a scalar multiple,
as can be checked on four coordinate pairs. -/
private theorem proportional_of_divides {a b : Vec k 4} (nz : segreFreeQuadric a ≠ 0)
    (dvd : segreFreeQuadric a ∣ segreFreeQuadric b) : ∃ t : k,b=t • a := by
  obtain ⟨g,hg⟩ := dvd
  have scalar : ∃ t : k,g=C t := by
    by_cases ng : g=0
    · exact ⟨0,by simp [ng]⟩
    have upper := (segreFreeQuadric_hom b).totalDegree_le
    rw [hg,totalDegree_mul_of_isDomain nz ng,(segreFreeQuadric_hom a).totalDegree nz] at upper
    exact ⟨_,totalDegree_eq_zero_iff_eq_C.mp (show g.totalDegree=0 by omega)⟩
  obtain ⟨t,rfl⟩ := scalar
  have atPoint (v : Vec k 4) := congrArg (eval v) hg
  refine ⟨t,funext fun j ↦ ?_⟩
  fin_cases j
  · simpa [segreFreeQuadric,mul_comm] using atPoint ![1,0,1,0]
  · simpa [segreFreeQuadric,mul_comm] using atPoint ![1,0,0,1]
  · simpa [segreFreeQuadric,mul_comm] using atPoint ![0,1,1,0]
  · simpa [segreFreeQuadric,mul_comm] using atPoint ![0,1,0,1]

namespace SegreFreeCoordinateFrame
variable {K : Type} [Field K] {n : ℕ} {F : Poly K n}

theorem coprime_of_regular (D : SegreFreeCoordinateFrame F) (rank : 2 ≤ finrank (Alg K) D.freeMap.range)
    {a : D.freeMap.range} (reg : a.val 0*a.val 3-a.val 1*a.val 2 ≠ 0) : D.coprimeOutputs := by
  have na : a.val ≠ 0 := fun h ↦ reg (by simp [h])
  have nz : a ≠ 0 := fun h ↦ na (congrArg Subtype.val h)
  have proper : (Alg K ∙ a) ≠ ⊤ := by
    intro top
    have one : finrank (Alg K) (Alg K ∙ a) = 1 := finrank_span_singleton nz
    rw [top,finrank_top] at one
    omega
  obtain ⟨b,out⟩ := SetLike.exists_notMem_of_ne_top _ proper
  have irr := segreFreeQuadric_irreducible reg
  refine ⟨a,b,na,irr.isRelPrime_iff_not_dvd.mpr ?_⟩
  intro dvd
  obtain ⟨t,eq⟩ := proportional_of_divides irr.ne_zero dvd
  exact out (Submodule.mem_span_singleton.mpr ⟨t,Subtype.ext eq.symm⟩)

theorem coprime_of_rank_three [CharZero K] (D : SegreFreeCoordinateFrame F)
    (rank : 3 ≤ finrank (Alg K) D.freeMap.range) : D.coprimeOutputs := by
  obtain ⟨a,reg⟩ := segreFreeOutput_exists_regular _ rank
  exact D.coprime_of_regular (by omega) reg

end SegreFreeCoordinateFrame

end DimensionGrowth
