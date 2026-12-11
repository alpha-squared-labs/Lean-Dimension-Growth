/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.BinaryConicFibres
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicReconstruction
import DimensionGrowth.Proofs.Arithmetic.Heights.Specialization.ProjectedIntegralEquation
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.SmoothConicFrames
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-! Uniform integral counts for regular binary quadratic fibres. A
different affine quadratic may be used on each parameter. The original
box determines either a bounded point set or a bounded scalar model. -/

@[expose] public noncomputable section
open Module MvPolynomial Matrix
namespace DimensionGrowth

def conicExponent : Fin 6 → (Fin 2 →₀ ℕ) :=
  ![Finsupp.single 0 2, Finsupp.single 0 1 + Finsupp.single 1 1, Finsupp.single 1 2,
    Finsupp.single 0 1, Finsupp.single 1 1, 0]

def affineBinaryPolynomial {k : Type} [Field k] (q : Vec k 6) : Poly k 2 :=
  ∑ i, monomial (conicExponent i) (q i)

theorem affineBinaryPolynomial_eval {k : Type} [Field k] (q : Vec k 6) (x : Vec k 2) :
    eval x (affineBinaryPolynomial q) = affineBinaryValue q (x 0) (x 1) := by
  simp [affineBinaryPolynomial,conicExponent,Fin.sum_univ_succ,eval_monomial,Finsupp.prod_fintype,
    Fin.prod_univ_two,Finsupp.single_apply,affineBinaryValue]
  ring

private theorem affineBinaryPolynomial_coeff {k : Type} [Field k] (q : Vec k 6) (i : Fin 6) :
    (affineBinaryPolynomial q).coeff (conicExponent i) = q i := by
  have inj : Function.Injective conicExponent := by
    intro i j h
    have hx := DFunLike.congr_fun h 0
    have hy := DFunLike.congr_fun h 1
    fin_cases i <;> fin_cases j <;> simp [conicExponent] at hx hy ⊢
  simp [affineBinaryPolynomial,coeff_monomial,inj.eq_iff]

private def ternaryConic {k : Type} [Field k] (q : Vec k 6) : Poly k 3 :=
  C (q 0)*(X 1*X 1)+C (q 1)*(X 1*X 2)+C (q 2)*(X 2*X 2)+
  C (q 3)*(X 1*X 0)+C (q 4)*(X 2*X 0)+C (q 5)*(X 0*X 0)

private theorem ternaryConic_hom {k : Type} [Field k] (q : Vec k 6) : (ternaryConic q).IsHomogeneous 2 := by
  have h (c : k) (i j : Fin 3) : (C c*(X i*X j) : Poly k 3).IsHomogeneous 2 :=
    ((isHomogeneous_X k i).mul (isHomogeneous_X k j)).C_mul c
  exact (((((h _ _ _).add (h _ _ _)).add (h _ _ _)).add (h _ _ _)).add (h _ _ _)).add (h _ _ _)

/-- A nonzero critical numerator makes the projective ternary conic
smooth. This also works after scalar extension to the algebraic closure. -/
theorem affineBinaryPolynomial_regular {k : Type} [Field k] [CharZero k] (q : Vec k 6)
    (hm : affineBinaryCritical q ≠ 0) : Irreducible (affineBinaryPolynomial q) ∧
      (affineBinaryPolynomial q).totalDegree = 2 := by
  let F := ternaryConic q
  let M : Matrix (Fin 3) (Fin 3) k :=
    !![2*q 5,q 3,q 4; q 3,2*q 0,q 1; q 4,q 1,2*q 2]
  have det : M.det ≠ 0 := by
    intro zero
    apply hm
    rw [show affineBinaryCritical q = -(2*q 0)*M.det by
      simp [affineBinaryCritical,affineBinaryDiscriminant,M,Matrix.det_fin_three]; ring,zero,mul_zero]
  have smooth (z : Vec k 3) (hz : z ∈ singularCone F) : z = 0 := by
    have zero : M *ᵥ z = 0 := by
      funext i
      have gradient := hz.2 i
      fin_cases i <;> simp [F,ternaryConic,pderiv_X,Derivation.leibniz] at gradient <;>
        simp [M,Matrix.mulVec,dotProduct,Fin.sum_univ_three] <;> linear_combination gradient
    exact Matrix.mulVec_injective_of_det_ne_zero det (zero.trans (Matrix.mulVec_zero M).symm)
  have hom := ternaryConic_hom q
  have irr := ternaryQuadric_irreducible_of_smooth F hom smooth
  have chart : firstChart 1 F = affineBinaryPolynomial q := MvPolynomial.funext fun x ↦ by
    rw [firstChart_eval,affineBinaryPolynomial_eval]
    simp only [F,ternaryConic,map_add,map_mul,eval_C,eval_X]
    change q 0*(x 0*x 0)+q 1*(x 0*x 1)+q 2*(x 1*x 1)+q 3*(x 0*1)+q 4*(x 1*1)+q 5*(1*1) = _
    unfold affineBinaryValue
    ring
  have full := firstChart_degree_of_irreducible hom irr (by decide)
  exact ⟨chart ▸ firstChart_irreducible hom irr (by decide) full,chart ▸ full⟩

/-- A smooth affine conic with two distinct geometric points at infinity
has O(T^η) integral points. This chart has a nonzero x² coefficient.
Relative box widths, arbitrary number fields and arbitrary coefficients
are allowed. -/
theorem regularBinaryConic_boxCount (K : Type) [Field K] [NumberField K] (η : ℝ) (hη : 0 < η) :
    ∃ C > (0:ℝ), ∀ (q : Vec K 6) (B : ℝ), 2 ≤ B → q 0 ≠ 0 → affineBinaryDiscriminant q ≠ 0 →
      affineBinaryCritical q ≠ 0 → CardBound (zeroBox (affineBinaryPolynomial q) B) (C*B^η) := by
  classical
  obtain ⟨M,rebuild⟩ := polynomialCoefficient_reconstruction K 2 2 6 (by decide)
  obtain ⟨A,hA,power⟩ := constant_times_power_bound M 12
  have ap := zero_lt_one.trans_le hA
  obtain ⟨C,hC,conic⟩ := regularBinaryConic_houseCount (finrank ℚ K) (η/A) (div_pos hη ap)
  refine ⟨max M C,hC.trans_le (le_max_right ..),?_⟩
  intro q B hB ha hd hm
  let f := affineBinaryPolynomial q
  have bo : 1 ≤ B := by linarith
  have bp := zero_lt_one.trans_le bo
  let ι := algebraMap K (Alg K)
  have mapF : geometric f = affineBinaryPolynomial (ι ∘ q) := by
    simp [f,affineBinaryPolynomial,geometric,ι,map_monomial]
  have crit : affineBinaryCritical (ι ∘ q) ≠ 0 := by
    simpa only [affineBinaryCritical,affineBinaryDiscriminant,Function.comp_apply,map_add,map_sub,map_mul,
      map_pow,map_ofNat] using (map_ne_zero ι).mpr hm
  have irr := mapF ▸ (affineBinaryPolynomial_regular (ι ∘ q) crit).1
  have deg := (affineBinaryPolynomial_regular q hm).2
  have slots : f.support.card ≤ 6 := by
    have le : f.support ⊆ Finset.univ.image conicExponent := by
      intro e he
      by_contra out
      have ne (j : Fin 6) : conicExponent j ≠ e := fun eq ↦ out (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,eq⟩)
      exact (mem_support_iff.mp he) (by simp [f,affineBinaryPolynomial,coeff_monomial,ne])
    exact (Finset.card_le_card le).trans (Finset.card_image_le.trans_eq (by simp))
  rcases rebuild B bo f irr deg.le (by omega) with small | ⟨s,ns,coeff⟩
  · have bound : CardBound (zeroBox f B) M := by simpa using small
    exact bound.weaken ((le_max_left ..).trans (le_mul_of_one_le_right
      (hC.trans_le (le_max_right ..)).le (Real.one_le_rpow bo hη.le)))
  let q' (i : Fin 6) := s*q i
  have scaled (i) : (s • f).coeff (conicExponent i) = q' i := by
    simp [f,q',affineBinaryPolynomial_coeff,smul_eq_mul]
  have above : B ≤ B^A := (Real.rpow_one B).symm.le.trans (Real.rpow_le_rpow_of_exponent_le bo hA)
  have big := hB.trans above
  have bounded (i) : HouseBound (q' i) (B^A) := by
    rw [← scaled]
    by_cases inside : conicExponent i ∈ (s • f).support
    · exact HouseBound.of_width ⟨(coeff _ inside).1,fun v ↦ ((coeff _ inside).2 v).trans
        ((by simpa only [Real.rpow_ofNat] using power B hB) : M*B^(2*6) ≤ B^A)⟩ (bo.trans above)
    · rw [notMem_support_iff.mp inside]
      exact ⟨isIntegral_zero ..,fun v ↦ by simp; positivity⟩
  have ds : affineBinaryDiscriminant q' = s^2*affineBinaryDiscriminant q := by
    unfold affineBinaryDiscriminant; dsimp [q']; ring
  have ms : affineBinaryCritical q' = s^4*affineBinaryCritical q := by
    unfold affineBinaryCritical; rw [ds]; dsimp [q']; ring
  have pts := conic K le_rfl q' (B^A) big bounded (mul_ne_zero ns ha)
    (ds ▸ mul_ne_zero (pow_ne_zero _ ns) hd) (ms ▸ mul_ne_zero (pow_ne_zero _ ns) hm)
  let pair (x : Vec K 2) := (x 0,x 1)
  have inject : Function.Injective pair := fun _ _ eq ↦ funext fun i ↦ by
    fin_cases i
    · exact congrArg Prod.fst eq
    · exact congrArg Prod.snd eq
  have maps (x) (hx : x ∈ zeroBox f B) : pair x ∈ {p : K × K | affineBinaryValue q' p.1 p.2 = 0 ∧
      HouseBound p.1 (B^A) ∧ HouseBound p.2 (B^A)} := by
    have orig := (affineBinaryPolynomial_eval q x).symm.trans hx.2
    have bound (j) := (HouseBound.of_width (x := x j) ⟨hx.1.1 j,hx.1.2 j⟩ bo).mono above
    refine ⟨?_,bound 0,bound 1⟩
    change affineBinaryValue q' (x 0) (x 1) = 0
    calc
      _ = s*affineBinaryValue q (x 0) (x 1) := by unfold affineBinaryValue; dsimp [q']; ring
      _ = 0 := by rw [orig,mul_zero]
  refine ⟨Set.Finite.of_injOn maps inject.injOn pts.1,(Nat.cast_le.mpr
    (Set.ncard_le_ncard_of_injOn pair maps inject.injOn pts.1)).trans (pts.2.trans ?_)⟩
  rw [← Real.rpow_mul bp.le,show A*(η/A) = η by field_simp]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg bp.le _)

end DimensionGrowth
