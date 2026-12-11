/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.Sections.CubicFrameCofactors
public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.MinimumFrameCoordinates
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! A smooth ternary cubic controls the product of widths of three
essential linear forms. Evaluation of one nonzero partial derivative on
the widest axis bounds the cube of the Plücker height of their span. -/

public noncomputable section
open Matrix Module NumberField MvPolynomial
namespace DimensionGrowth

theorem smoothCubic_axisDerivative {k : Type} [Field k] [CharZero k] {H : Poly k 3}
    (hom : H.IsHomogeneous 3) (smooth : singularCone H ⊆ {0}) (i : Fin 3) :
    ∃ j, eval (Pi.single i 1) (pderiv j H) ≠ 0 := by
  by_contra! all
  let e : Vec k 3 := Pi.single i 1
  have eq := congrArg (eval e) hom.sum_X_mul_pderiv
  simp only [map_sum,map_mul,all,mul_zero,Finset.sum_const_zero,nsmul_eq_mul,map_natCast,e] at eq
  have on : eval e H = 0 := (mul_eq_zero.mp eq.symm).resolve_left (by norm_num)
  have zero : e = 0 := smooth ⟨on,all⟩
  exact (one_ne_zero : (1:k) ≠ 0) (by simpa [e] using congrFun zero i)

/-- The same axis derivative multiplies every cubed Plücker coordinate,
including the zero coordinates. -/
theorem cubicPolar_frameMinor {k : Type} [Field k] {n : ℕ} (A : Matrix (Fin 3) (Fin n) k)
    (H : Poly k 3) (hom : H.IsHomogeneous 3) (c : Fin 3 → Fin n) (i j : Fin 3) :
    eval (frameCofactorLift A c i) (polar (linearPullback A.mulVecLin H) (frameCofactorLift A c j)) =
      (rowMinor A c)^3 * eval (Pi.single i 1) (pderiv j H) := by
  let D := rowMinor A c
  rw [polar_linearPullback,eval_linearPullback,frameCofactorLift_image,frameCofactorLift_image]
  have scaled : polar H (D • Pi.single j (1:k)) = D • pderiv j H := by
    simp [polar,Pi.single_apply,Pi.smul_apply,ite_smul,mul_ite,eq_comm]
  rw [scaled,smul_eq_C_mul,map_mul,eval_C,(show (pderiv j H).IsHomogeneous 2 from hom.pderiv).eval_smul]
  dsimp only [D]
  ring

/-- With integral rows of widths Lᵢ and coefficient width E for the
pullback, J³ ≪ E (∏ Lᵢ)². All constants are independent of the frame
and the cubic. -/
theorem smoothCubic_essentialSpan_height (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ (U : Submodule K (Vec K n)) (b : Basis (Fin 3) K U) (L : Fin 3 → ℝ)
      (H : Poly K 3), H.IsHomogeneous 3 → singularCone H ⊆ {0} → (∀ i, 1 ≤ L i) →
      (∀ i, (b i : Vec K n) ∈ integralBox K n (L i)) →
      let A := Matrix.of fun i ↦ (b i : Vec K n)
      ∀ E ≥ (1:ℝ), largeCoefficients (linearPullback A.mulVecLin H) E →
        planeHeight U ^ 3 ≤ C * E * (∏ i, L i)^2 := by
  classical
  obtain ⟨D,hD,polarBound⟩ := cubicPolar_width K n
  let T := (18:ℝ)^finrank ℚ K
  have oneT : 1 ≤ T := one_le_pow₀ (by norm_num)
  let C := D*T^3
  have oneC : 1 ≤ C := one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ oneT)
  refine ⟨C,oneC,?_⟩
  intro U b L H hom smooth unit box A E hE coeff
  obtain ⟨i,_,largest⟩ := Finset.univ.exists_max_image L Finset.univ_nonempty
  obtain ⟨j,nonzero⟩ := smoothCubic_axisDerivative hom smooth i
  let W := ∏ t, L t
  have posW : 1 ≤ W := Finset.one_le_prod₀ fun t _ ↦ unit t
  have pos (t) : 1 ≤ cofactorWidth L t := Finset.one_le_prod₀ fun l _ ↦ unit l
  have cross : cofactorWidth L j ≤ (L i)^2 := by
    calc
      _ ≤ ∏ _ ∈ Finset.univ.erase j, L i := Finset.prod_le_prod₀
        (fun l _ ↦ zero_le_one.trans (unit l)) (fun l _ ↦ largest l (Finset.mem_univ _))
      _ = _ := by simp
  have budget : (cofactorWidth L i)^2 * cofactorWidth L j ≤ W^2 := by
    dsimp only [W]
    rw [← cofactorWidth_mul L i, mul_pow]
    exact mul_le_mul_of_nonneg_left cross (sq_nonneg _)
  let α := eval (Pi.single i 1) (pderiv j H)
  have bounds (c : Fin 3 → Fin n) : integralWidth (α*(rowMinor A c)^3) (C*E*W^2) := by
    have lift (t) := frameCofactorLift_box A L unit box c t
    have h := polarBound _ (homogeneous_linearPullback A.mulVecLin hom) (zero_le_one.trans hE)
      (mul_nonneg (zero_le_one.trans oneT) (zero_le_one.trans (pos i)))
      (mul_nonneg (zero_le_one.trans oneT) (zero_le_one.trans (pos j)))
      coeff _ _ (lift i) (lift j)
    rw [cubicPolar_frameMinor A H hom] at h
    have bound : D*E*(T*cofactorWidth L i)^2*(T*cofactorWidth L j) ≤ C*E*W^2 := by
      calc
        _ = C*E*(cofactorWidth L i^2*cofactorWidth L j) := by dsimp [C]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left budget (by positivity)
    rw [mul_comm α]
    exact ⟨h.1,fun v ↦ (h.2 v).trans bound⟩
  have bound := height_of_integralWidth (fun c ↦ α*(rowMinor A c)^3)
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le oneC hE) (one_le_pow₀ posW)) bounds
  change Height.mulHeight (α • (fun c ↦ (rowMinor A c)^3)) ≤ _ at bound
  rw [Height.mulHeight_smul_eq_mulHeight _ nonzero] at bound
  change Height.mulHeight ((rowMinor A)^3) ≤ C*E*W^2 at bound
  rw [Height.mulHeight_pow] at bound
  rw [planeHeight_eq_minors U b]
  exact bound

/-- Rescale the entire coefficient tuple by a single field element. -/
theorem cubicFrame_balanceCoefficients (K : Type) [Field K] [NumberField K] :
    ∃ a ≥ (1 : ℝ), ∀ (n : ℕ) (P : Poly K n), ∃ s : Kˣ,
      largeCoefficients ((s : K) • P) (a * coeffHeight P) := by
  classical
  obtain ⟨a, ha, balance⟩ := balancedIntegralTuple K
  refine ⟨a, ha, ?_⟩
  intro n P
  by_cases nz : P = 0
  · subst P
    exact ⟨1, by simp [largeCoefficients]⟩
  let e := Fintype.equivFin P.support
  let y (i) := P.coeff (e.symm i).val
  obtain ⟨m, hm⟩ := support_nonempty.mpr nz
  have hy : y ≠ 0 := by
    intro eq
    exact mem_support_iff.mp hm (by simpa [y] using congrFun eq (e ⟨m,hm⟩))
  have height : Height.mulHeight y = coeffHeight P :=
    Height.mulHeight_comp_equiv e.symm (fun m : P.support ↦ P.coeff m.val)
  obtain ⟨s,box⟩ := balance _ y hy
  rw [height] at box
  refine ⟨s, fun m hm ↦ ?_⟩
  have mem : m ∈ P.support := by
    apply MvPolynomial.mem_support_iff.mpr
    intro h
    exact mem_support_iff.mp hm (by simp [AddMonoidAlgebra.coeff_smul,Finsupp.smul_apply,h])
  let j := e ⟨m,mem⟩
  have eq : (((s:K) • P).coeff m) = (s • y) j := by
    simp [y,j,AddMonoidAlgebra.coeff_smul,Finsupp.smul_apply,Units.smul_def]
  exact eq ▸ ⟨box.1 j,box.2 j⟩

/-- Choose the three short rows before the cubic. For every smooth
ternary cubic in these coordinates the product of their integral widths
is bounded by the projective coefficient height of its ambient pullback. -/
theorem smoothCubic_minimumFrame (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ U : Submodule K (Vec K n), finrank K U = 3 →
      ∃ (b : Basis (Fin 3) K U) (L : Fin 3 → ℝ),
        (∀ i, L i = 2 * relMinimum U (i.val+1)) ∧ (∀ i, 1 ≤ L i) ∧
        (∀ i, (b i : Vec K n) ∈ integralBox K n (L i)) ∧
        ∀ H : Poly K 3, H.IsHomogeneous 3 → singularCone H ⊆ {0} →
          ∏ i, L i ≤ C * coeffHeight (linearPullback (Matrix.of fun i ↦ (b i : Vec K n)).mulVecLin H) := by
  classical
  obtain ⟨m,_,minima⟩ := minimaProduct_le_planeHeight K n
  obtain ⟨D,hD,essential⟩ := smoothCubic_essentialSpan_height K n
  obtain ⟨a,ha,balance⟩ := cubicFrame_balanceCoefficients K
  let k := max 1 (8*m)
  have hk : 1 ≤ k := le_max_left ..
  refine ⟨k^3*D*a,one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hk) hD) ha,?_⟩
  intro U rank
  obtain ⟨basis,box⟩ := relativeMinimumBasis U
  let b := basis.reindex (finCongr rank)
  let L (i : Fin 3) := 2 * relMinimum U (i.val+1)
  have fits (i : Fin 3) : (b i : Vec K n) ∈ integralBox K n (L i) := by
    simpa only [b,L,Basis.reindex_apply,finCongr_symm,finCongr_apply,Fin.val_cast] using box ((finCongr rank).symm i)
  have unit (i : Fin 3) : 1 ≤ L i := by
    have h := relMinimum_one_le U (j := i.val+1) (by omega) (by omega)
    dsimp only [L]
    linarith
  refine ⟨b,L,fun _ ↦ rfl,unit,fits,?_⟩
  intro H hom smooth
  let A := Matrix.of fun i ↦ (b i : Vec K n)
  let P := linearPullback A.mulVecLin H
  let W := ∏ i, L i
  have hW : 1 ≤ W := Finset.one_le_prod₀ fun i _ ↦ unit i
  have wp : 0 < W^2 := pow_pos (zero_lt_one.trans_le hW) _
  have short : W ≤ k*planeHeight U := by
    have bound := minima U
    rw [rank] at bound
    change (∏ i : Fin 3, 2 * relMinimum U (i.val+1)) ≤ _
    rw [Finset.prod_mul_distrib,Fin.prod_const]
    calc
      _ ≤ 2^3*(m*planeHeight U) := mul_le_mul_of_nonneg_left bound (by norm_num)
      _ = (8*m)*planeHeight U := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (Height.mulHeight_pos _).le
  obtain ⟨s,size⟩ := balance n P
  have scaled : linearPullback A.mulVecLin ((s:K) • H) = (s:K) • P := by
    simp [P,linearPullback,smul_eq_C_mul]
  have regular : singularCone ((s:K) • H) ⊆ {0} := by
    simpa [smul_eq_C_mul,singularCone,s.ne_zero] using smooth
  have homogeneous : ((s:K) • H).IsHomogeneous 3 := by
    simpa only [smul_eq_C_mul] using hom.C_mul (s:K)
  have cube := essential U b L _ homogeneous regular unit fits (a*coeffHeight P)
    (one_le_mul_of_one_le_of_one_le ha (Height.one_le_mulHeight _)) (scaled ▸ size)
  apply (mul_le_mul_iff_left₀ wp).mp
  calc
    W * W^2 = W^3 := by ring
    _ ≤ (k*planeHeight U)^3 := pow_le_pow_left₀ (zero_le_one.trans hW) short _
    _ = k^3 * planeHeight U^3 := mul_pow ..
    _ ≤ k^3 * (D * (a*coeffHeight P) * W^2) :=
      mul_le_mul_of_nonneg_left cube (pow_nonneg (zero_le_one.trans hk) _)
    _ = k^3*D*a * coeffHeight P * W^2 := by ring

end DimensionGrowth
