/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Heights.CoefficientHeights.BoundaryDiscriminantHeight
public import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.RingTheory.Localization.AtPrime.Extension

/-! For a projected boundary branch, a unit denominator preserves the
half-depth at every ramification index. The lower bound for the height
of an irreducible binary factor uses the local splitting chart. -/

public noncomputable section
open NumberField Polynomial IsLocalRing Matrix
open scoped Classical
namespace DimensionGrowth

/-- In a valuation ring, elements whose squares lie in J form an ideal,
including when the valuation of J is odd. -/
private def squareDepthIdeal {S : Type*} [CommRing S] [PreValuationRing S] (J : Ideal S) : Ideal S where
  carrier := {x | x^2 ∈ J}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change (x+y)^2 ∈ J
    rcases ValuationRing.dvd_total x y with ⟨a,rfl⟩ | ⟨a,rfl⟩
    · rw [show (x+x*a)^2 = x^2*(1+a)^2 by ring]
      exact J.mul_mem_right _ hx
    · rw [show (y*a+y)^2 = y^2*(a+1)^2 by ring]
      exact J.mul_mem_right _ hy
  smul_mem' := by
    intro a x hx
    change (a*x)^2 ∈ J
    rw [mul_pow]
    exact J.mul_mem_left _ hx

/-- For any two projective representatives with transverse coordinates
of half-depth, the affine roots in a common unit chart differ to the
same depth. The last coordinates need not coincide. -/
theorem projectedBoundary_rootDifferences {S : Type*} [CommRing S] [PreValuationRing S]
    (J : Ideal S) (A : Matrix (Fin 2) (Fin 3) S) (z w : Vec S 3) (r s : S)
    (hz : z 0^2 ∈ J ∧ z 1^2 ∈ J) (hw : w 0^2 ∈ J ∧ w 1^2 ∈ J)
    (uz : IsUnit ((A *ᵥ z) 1)) (uw : IsUnit ((A *ᵥ w) 1))
    (zr : r*(A *ᵥ z) 1 = (A *ᵥ z) 0) (ws : s*(A *ᵥ w) 1 = (A *ᵥ w) 0) :
    (r-s)^2 ∈ J := by
  let L := squareDepthIdeal J
  let q := Ideal.Quotient.mk L
  have image (x : Vec S 3) (hx : x 0^2 ∈ J ∧ x 1^2 ∈ J) (i : Fin 2) :
      q ((A *ᵥ x) i) = q (A i 2)*q (x 2) := by
    have h0 : q (x 0) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx.1
    have h1 : q (x 1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hx.2
    simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_three,map_add,map_mul,h0,h1,mul_zero,zero_add]
  change r-s ∈ L
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q (r-s) = 0
  rw [map_sub,sub_eq_zero]
  apply ((uz.map q).mul (uw.map q)).mul_right_cancel
  have one := congrArg q zr
  have two := congrArg q ws
  rw [map_mul] at one two
  calc
    _ = q ((A *ᵥ z) 0)*q ((A *ᵥ w) 1) := by rw [← mul_assoc,one]
    _ = q ((A *ᵥ w) 0)*q ((A *ᵥ z) 1) := by
      rw [image z hz,image w hw,image w hw,image z hz]; ring
    _ = _ := by rw [← two]; ring

/-- The height lower bound H ≥ c (N P)^(m/4) for one irreducible
boundary factor, 2 ≤ m ≤ 4. The local data are the root enumeration
of this factor, the original transverse depth, and a common projection
with unit denominators in the splitting valuation ring. -/
theorem projectedBoundaryFactor_height (K : Type) [Field K] [NumberField K] {m : ℕ}
    (lo : 2 ≤ m) (hi : m ≤ 4) :
    ∃ c > (0:ℝ), ∀ (f : Polynomial (Integers K)) (P : Ideal (Integers K)) [P.IsPrime],
      P ≠ ⊥ → f.natDegree = m → Irreducible (f.map (algebraMap (Integers K) K)) →
      (∃ j, f.coeff j ∉ P) →
      let R := Localization.AtPrime P
      let F := f.map (algebraMap (Integers K) R)
      ∀ (S : Type) [CommRing S] [IsDomain S] [PreValuationRing S] [Algebra R S] [Module.FaithfullyFlat R S]
        (r : Fin F.natDegree → S) (z : Fin F.natDegree → Vec S 3) (A : Matrix (Fin 2) (Fin 3) S),
        F.IsRootEnumeration r →
        let J := (maximalIdeal R).map (algebraMap R S)
        (∀ i, (z i 0)^2 ∈ J ∧ (z i 1)^2 ∈ J ∧ IsUnit ((A *ᵥ z i) 1) ∧
          r i*(A *ᵥ z i) 1 = (A *ᵥ z i) 0) →
        c*(P.absNorm:ℝ)^((m:ℝ)/4) ≤ Height.mulHeight (fun i : Fin (m+1) ↦ (f.coeff i:K)) := by
  obtain ⟨C,hC,height⟩ := boundaryDiscriminant_heightPower K m
  let d := 2*m-2
  let k := (d:ℝ)⁻¹
  have dp : 0 < d := by dsimp [d]; omega
  have cp := zero_lt_one.trans_le hC
  refine ⟨(C^k)⁻¹,inv_pos.mpr (Real.rpow_pos_of_pos cp _),?_⟩
  intro f P _ nP df irr primitive R F S _ _ _ _ _ r z A roots J point
  let φ := algebraMap (Integers K) K
  let ψ := algebraMap (Integers K) R
  have dF : F.natDegree = m := (natDegree_map_eq_of_injective (IsLocalization.injective R
    P.primeCompl_le_nonZeroDivisors) f).trans df
  have dk := (natDegree_map_eq_of_injective (f := φ) RingOfIntegers.coe_injective f).trans df
  let hP : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance nP
  have coprime : IsCoprime P f.contentIdeal := by
    obtain ⟨j,hj⟩ := primitive
    exact Ideal.isCoprime_iff_sup_eq.mpr (hP.out.2 _ (left_lt_sup.mpr fun inc ↦ hj (inc (f.coeff_mem_contentIdeal j))))
  have nd : f.formDiscr m ≠ 0 := by
    have sep := (discr_ne_zero_iff irr.ne_zero).mpr irr.separable
    rwa [← formDiscr_of_natDegree_eq dk,formDiscr_map,map_ne_zero_iff _ RingOfIntegers.coe_injective] at sep
  have localGain := boundaryFormDiscr_mem (maximalIdeal R) F (dF ▸ lo) (dF ▸ hi) r roots (by
    intro i j _
    exact projectedBoundary_rootDifferences J A (z i) (z j) (r i) (r j)
      ⟨(point i).1,(point i).2.1⟩ ⟨(point j).1,(point j).2.1⟩
      (point i).2.2.1 (point j).2.2.1 (point i).2.2.2 (point j).2.2.2)
  rw [dF] at localGain
  have gain : f.formDiscr m ∈ P^(m.choose 2) := by
    rw [← IsLocalization.AtPrime.under_maximalIdeal_pow P R]
    change ψ (f.formDiscr m) ∈ (maximalIdeal R)^(m.choose 2)
    simpa only [F,formDiscr_map] using localGain
  let H := Height.mulHeight (fun i : Fin (m+1) ↦ (f.coeff i:K))
  have est : (P.absNorm:ℝ)^(m.choose 2) ≤ C*H^d :=
    height f P _ (fun zero ↦ irr.ne_zero (by simp [zero])) df.le nd coprime gain
  have exp : ((m.choose 2:ℕ):ℝ)*k = (m:ℝ)/4 := by
    dsimp only [k,d]
    interval_cases m <;> norm_num [Nat.choose]
  have kpos : 0 ≤ k := by dsimp [k]; positivity
  have bound := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg P.absNorm) _) est kpos
  rw [← Real.rpow_natCast (P.absNorm:ℝ),← Real.rpow_mul (Nat.cast_nonneg _),exp,
    Real.mul_rpow cp.le (pow_nonneg (Height.mulHeight_pos _).le _),
    Real.pow_rpow_inv_natCast (Height.mulHeight_pos _).le dp.ne'] at bound
  exact (inv_mul_le_iff₀ (Real.rpow_pos_of_pos cp _)).mpr bound

end DimensionGrowth
