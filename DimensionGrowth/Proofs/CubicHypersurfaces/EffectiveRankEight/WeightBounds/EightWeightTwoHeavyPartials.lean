/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.WeightBounds.EightWeightDoubleBoundary
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Fivefolds.FivefoldHeavyPartials
import Mathlib.Algebra.MvPolynomial.Division

/-! When exactly two coordinates have weight above a half, failure of
the linear-coordinate budget forces their partial derivatives to be
quadrics in the first three rows. Modulo the lightest row, only the
square of the second row survives. -/
public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- The support calculation is over the field of the actual weight frame.
In particular the two scalars of the surviving square need no descent. -/
theorem eightWeight_twoHeavyPartials {k : Type} [Field k] [CharZero k] {G : Poly k 8} {w : Vec ℝ 8}
    (geo : geoForm 3 G) (cod : singularCodim G 3) (weights : normalWeights G w)
    (four : w (Tuple.sort w 0)+2*w (Tuple.sort w 4)≤1)
    (five : 2*w (Tuple.sort w 1)+w (Tuple.sort w 5)≤1) (light : w (Tuple.sort w 5)≤1/2)
    (outside : 50/19<∑ i ∈ Finset.univ.erase (Tuple.sort w 7),w i) :
    let σ := Tuple.sort w
    ∀ p : Fin 8,6≤p → ∀ a ∈ (pderiv (σ p) G).support, ∃ i j : Fin 3,
      a=quadraticMonomialIndex (σ (i.castAdd 5)) (σ (j.castAdd 5)) ∧ (i=0 ∨ j=0 ∨ (i=1 ∧ j=1)) := by
  intro σ
  let u := w ∘ σ
  have ord : Monotone u := Tuple.monotone_sort w
  have back (i) : u (σ.symm i)=w i := congrArg w (σ.apply_symm_apply i)
  have total : (∑ i,w i)=u 0+u 1+u 2+u 3+u 4+u 5+u 6+u 7 := by
    rw [←Equiv.sum_comp σ w];simp only [Fin.sum_univ_castSucc,Fin.sum_univ_zero,zero_add];rfl
  have erase := Finset.univ.sum_erase_add w (Finset.mem_univ (σ 7))
  rw [total] at erase
  change (∑ i ∈ Finset.univ.erase (σ 7),w i)+u 7=_ at erase
  change 50/19<∑ i ∈ Finset.univ.erase (σ 7),w i at outside
  have double := eightWeight_noDoubleBoundary geo cod weights
  change u 1+2*u 2≤1 at double
  change u 0+2*u 4≤1 at four
  change 2*u 1+u 5≤1 at five
  change u 5≤1/2 at light
  have high₃ : 1<u 0+u 3+u 6 := by
    linarith only [outside,erase,double,five,light,ord (by decide : (4:Fin 8)≤5)]
  have high₁₂ : 1<u 1+u 2+u 6 := by
    linarith only [outside,erase,four,light,ord (by decide : (3:Fin 8)≤4)]
  rintro p hp a ha
  obtain ⟨x,y,eq,cost⟩ := cubicPartial_weightedPair geo.1 weights (σ p) a ha
  let i := σ.symm x
  let j := σ.symm y
  have budget : u i+u j+u p≤1 := by simpa only [i,j,back,u,Function.comp_apply] using cost
  have small (i j : Fin 8) (fit : u i+u j+u p≤1) : i.val<3 := by
    by_contra! h
    have indexLe : (3:Fin 8) ≤ i := h
    linarith only [fit,high₃,ord indexLe,ord (Fin.zero_le j),ord hp]
  have same (i j : Fin 8) (fit : u i+u j+u p≤1) (ni : i.val≠0) (nj : j.val≠0) : i.val=1 := by
    by_contra bad
    have li : (2:Fin 8) ≤ i := by change 2 ≤ i.val;omega
    have lj : (1:Fin 8)≤j := by change 1≤j.val;omega
    linarith only [fit,high₁₂,ord li,ord lj,ord hp]
  have rev : u j+u i+u p≤1 := by linarith only [budget]
  let a' : Fin 3 := ⟨i.val,small i j budget⟩
  let b' : Fin 3 := ⟨j.val,small j i rev⟩
  refine ⟨a',b',?_,?_⟩
  · change a=quadraticMonomialIndex (σ i) (σ j)
    simpa only [i,j,Equiv.apply_symm_apply] using eq
  · by_cases ni : i.val=0
    · exact Or.inl (Fin.ext ni)
    by_cases nj : j.val=0
    · exact Or.inr (Or.inl (Fin.ext nj))
    exact Or.inr (Or.inr ⟨Fin.ext (same i j budget ni nj),Fin.ext (same j i rev nj ni)⟩)

/-- A nonzero ground-field combination of the high rows has polar
divisible by the first coordinate. The combination comes from cancelling
the two coefficients of the same monomial. -/
theorem eightWeight_twoHeavyCommonDirection {k : Type} [Field k] [CharZero k] {G : Poly k 8} {w : Vec ℝ 8}
    (geo : geoForm 3 G) (cod : singularCodim G 3) (weights : normalWeights G w)
    (four : w (Tuple.sort w 0)+2*w (Tuple.sort w 4)≤1)
    (five : 2*w (Tuple.sort w 1)+w (Tuple.sort w 5)≤1) (light : w (Tuple.sort w 5)≤1/2)
    (outside : 50/19<∑ i ∈ Finset.univ.erase (Tuple.sort w 7),w i) :
    let σ := Tuple.sort w
    ∃ a b : k,(a≠0 ∨ b≠0) ∧ X (σ 0) ∣ C a*pderiv (σ 6) G+C b*pderiv (σ 7) G := by
  classical
  intro σ
  let P (i : Fin 8) := pderiv (σ i) G
  let d := quadraticMonomialIndex (σ 1) (σ 1)
  let c (i : Fin 8) := (P i).coeff d
  have shape := eightWeight_twoHeavyPartials geo cod weights four five light outside
  have divi (p : Fin 8) (hi : 6≤p) : X (σ 0) ∣ P p-monomial d (c p) := by
    let R := P p-monomial d (c p)
    change X (σ 0) ∣ R
    rw [R.as_sum]
    apply Finset.dvd_sum
    intro t ht
    apply X_dvd_monomial.mpr
    right
    have ne : t≠d := by
      rintro rfl
      have nz := mem_support_iff.mp ht
      simp [R,c] at nz
    have occ : t∈(P p).support := by
      apply MvPolynomial.mem_support_iff.mpr
      simpa only [R,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,coeff_monomial,if_neg ne.symm,sub_zero] using mem_support_iff.mp ht
    obtain ⟨i,j,rfl,h⟩ := shape p hi t occ
    rcases h with rfl|rfl|⟨rfl,rfl⟩
    · simp [quadraticMonomialIndex,Finsupp.single_apply,σ]
    · simp [quadraticMonomialIndex,Finsupp.single_apply,σ]
    exact False.elim (ne rfl)
  by_cases h : c 6=0
  · exact ⟨1,0,Or.inl one_ne_zero,by simpa [h,P] using divi 6 (by decide)⟩
  obtain ⟨U,hU⟩ := divi 6 (by decide)
  obtain ⟨V,hV⟩ := divi 7 (by decide)
  refine ⟨c 7,-c 6,Or.inr (neg_ne_zero.mpr h),C (c 7)*U-C (c 6)*V,?_⟩
  have a := sub_eq_iff_eq_add.mp hU
  have b := sub_eq_iff_eq_add.mp hV
  change C (c 7)*P 6+C (-c 6)*P 7=_
  rw [a,b,map_neg,neg_mul,mul_add,mul_add,C_mul_monomial,C_mul_monomial,mul_comm (c 7) (c 6)]
  ring

end DimensionGrowth
