/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilPlaneProjection
import DimensionGrowth.Proofs.Arithmetic.LocalDeterminants.LocalJets
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicHeights
import Mathlib.Algebra.MvPolynomial.Funext

/-! The numerator on the seven free original coordinates is nonzero,
integral and of polynomial house. Its construction projects along two
pivot axes before counting any fibres. -/

@[expose] public noncomputable section
open MvPolynomial NumberField Module Matrix
namespace DimensionGrowth

theorem integralEval_congr_divisor {K : Type} [Field K] [NumberField K] {n : ℕ} (Q : Poly K n)
    (coeff : ∀ m ∈ Q.support, IsIntegral ℤ (Q.coeff m)) (x y : Vec K n) (l : K)
    (il : IsIntegral ℤ l) (nl : l ≠ 0) (ix : ∀ i, IsIntegral ℤ (x i)) (iy : ∀ i, IsIntegral ℤ (y i))
    (modulo : ∀ i, IsIntegral ℤ ((x i-y i)/l)) (div : IsIntegral ℤ (eval y Q/l)) :
    IsIntegral ℤ (eval x Q/l) := by
  let ι := algebraMap (𝓞 K) K
  obtain ⟨q,hq⟩ : Q ∈ Set.range (MvPolynomial.map ι) := MvPolynomial.mem_range_map_iff_coeffs_subset.mpr (by
    rintro u hu
    obtain ⟨m,hm,rfl⟩ := mem_coeffs_iff.mp hu
    exact ⟨⟨_,coeff m hm⟩,rfl⟩)
  let X (i) : 𝓞 K := ⟨x i,ix i⟩
  let Y (i) : 𝓞 K := ⟨y i,iy i⟩
  let L : 𝓞 K := ⟨l,il⟩
  let I := Ideal.span ({L} : Set (𝓞 K))
  have inc (i) : X i - Y i ∈ I := Ideal.mem_span_singleton.mpr ⟨⟨_,modulo i⟩,
    Subtype.ext (mul_div_cancel₀ _ nl).symm⟩
  obtain ⟨z,eq⟩ := Ideal.mem_span_singleton.mp (eval_sub_mem inc q)
  have rel : eval x Q-eval y Q = l*(z:K) := by
    have h := congrArg ι eq
    simp only [map_sub,map_mul,map_eval,hq,show ι ∘ X = x from rfl,show ι ∘ Y = y from rfl] at h
    exact h
  have result : eval x Q/l = (z:K)+eval y Q/l := by field_simp; linear_combination rel
  exact result ▸ z.property.add div

theorem pencilRows_house {K : Type} [Field K] [NumberField K] (Z : Vec K 9 →ₗ[K] Vec K 4) {H : ℝ}
    (unit : 1 ≤ H) (rows : Z '' integralBox K 9 1 ⊆ rectBox (fun _ ↦ H)) (x : Vec K 9) {T : ℝ}
    (small : ∀ j, HouseBound (x j) T) (i : Fin 4) : HouseBound (Z x i) (9*(H*T)) := by
  have coefficients (j : Fin 9) : HouseBound (Z.toMatrix' i j) H := by
    have test : Pi.single j (1:K) ∈ integralBox K 9 1 := by
      constructor
      · intro l; by_cases h : l=j <;> simp [h,Pi.single_eq_of_ne,isIntegral_zero,isIntegral_one]
      · intro l v; by_cases h : l=j <;> simp [h,Pi.single_eq_of_ne,zero_pow finrank_pos.ne']
    exact HouseBound.of_width (rows ⟨_,test,rfl⟩ i) unit
  have result := HouseBound.sum_const Finset.univ (fun j _ ↦ (coefficients j).mul (small j))
  rw [← Z.toMatrix'_mulVec x]
  simpa only [Matrix.mulVec,dotProduct,Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat] using result

theorem pencilProjection_divisorTest (K : Type) [Field K] [NumberField K] (A : ℝ) (hA : 1 ≤ A) :
    ∃ P ≥ (1:ℝ), ∀ (R : ℝ) (Z : Vec K 9 →ₗ[K] Vec K 4) (Y : Set (Vec K 4)) (t : K),
      2 ≤ R → Function.Surjective Z → Z '' integralBox K 9 1 ⊆ rectBox (fun _ ↦ R^A) →
      pencilPlaneDivisor (pencilSlopeSlice Y t) (R^A) →
      ∀ (σ : Equiv.Perm (Fin 9)) (δ : K) (a b : Vec K 9), δ ≠ 0 → HouseBound δ (2*(R^A)^2) →
      (∀ j, HouseBound (a j) (2*R^A) ∧ HouseBound (b j) (2*R^A)) →
      (∀ x, pencilProjection Z δ a b x = pencilProjection Z δ a b (pencilFreeLift σ (pencilFreeCoordinates σ x))) →
      let X := {x ∈ integralBox K 9 R | Z x ∈ pencilSlopeSlice Y t}
      X.Nonempty → ∃ E : Poly K 7, E ≠ 0 ∧ E.totalDegree ≤ 3 ∧
        (∀ w ∈ integralBox K 7 R, HouseBound (eval w E) (R^P)) ∧
        ∀ x ∈ X, HouseBound (Z x 1) (R^P) ∧ IsIntegral ℤ (eval (pencilFreeCoordinates σ x) E / Z x 1) := by
  obtain ⟨P,hP,cap⟩ := constant_times_power_bound (32*5000^3) (19*A)
  refine ⟨P,hP,?_⟩
  intro R Z Y t hR sur rows data σ δ a b nd hd ab free X nonempty
  obtain ⟨x₀,hx₀⟩ := nonempty
  obtain ⟨Q,d,deg,hom,nq,coeff,div⟩ := data
  let H := R^A
  have ru : 1 ≤ R := by linarith
  have rp := zero_lt_one.trans_le ru
  have hu : 1 ≤ H := Real.one_le_rpow ru (zero_le_one.trans hA)
  have hp := zero_lt_one.trans_le hu
  have rle : R ≤ H := (Real.rpow_one R).symm.le.trans (Real.rpow_le_rpow_of_exponent_le ru hA)
  let α := Z x₀ 0
  let β := Z x₀ 1
  have nb : β ≠ 0 := hx₀.2.2.1
  have slope : α/β = t := hx₀.2.2.2
  have raw (x : Vec K 9) (hx : x ∈ integralBox K 9 R) (i : Fin 4) : HouseBound (Z x i) (9*H^2) := by
    simpa [pow_two] using pencilRows_house Z hu rows x
      (fun j ↦ (HouseBound.of_width ⟨hx.1 j,hx.2 j⟩ ru).mono rle) i
  have ha := raw x₀ hx₀.1 0
  have hb := raw x₀ hx₀.1 1
  have za (i) : HouseBound (Z a i) (18*H^2) := (pencilRows_house Z hu rows a (fun j ↦ (ab j).1) i).mono (by dsimp only [H]; ring_nf; rfl)
  have zb (i) : HouseBound (Z b i) (18*H^2) := (pencilRows_house Z hu rows b (fun j ↦ (ab j).2) i).mono (by dsimp only [H]; ring_nf; rfl)
  let M := β • (pencilMiddleMap Z).comp ((pencilProjection Z δ a b).comp (pencilFreeLift σ))
  have onto : Function.Surjective M := pencilProjection_middleSurjective Z sur σ δ β nd nb a b free
  let E := linearPullback M Q
  have nonzero : E ≠ 0 := by
    intro zero
    apply nq
    apply MvPolynomial.funext
    intro v
    obtain ⟨w,rfl⟩ := onto v
    simpa only [map_zero] using (eval_linearPullback M w Q).symm.trans (congrArg (eval w) zero)
  have identity (x : Vec K 9) (i : Fin 2) : M (pencilFreeCoordinates σ x) i =
      β*(δ*Z x (Fin.natAdd 2 i)-Z x 0*Z a (Fin.natAdd 2 i)-Z x 1*Z b (Fin.natAdd 2 i)) := by
    change β * Z (pencilProjection Z δ a b (pencilFreeLift σ (pencilFreeCoordinates σ x))) _ = _
    simp only [← free,pencilProjection_apply,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  have coordinates (w : Vec K 7) (hw : w ∈ integralBox K 7 R) (i : Fin 2) : HouseBound (M w i) (5000*H^6) := by
    let x := pencilFreeLift σ w
    have xw : pencilFreeCoordinates σ x = w := by ext j; simp [x,pencilFreeCoordinates,pencilFreeLift]
    have box : x ∈ integralBox K 9 R := by
      have coord (j : Fin 9) : integralWidth (x j) R := by
        obtain ⟨u,rfl⟩ := σ.surjective j
        cases u using Fin.addCases (m := 7) (n := 2) with
        | left j => simpa [x,pencilFreeLift] using (show integralWidth (w j) R from ⟨hw.1 j,hw.2 j⟩)
        | right j => simpa [x,pencilFreeLift,-Fin.natAdd_eq_addNat] using
            (show integralWidth (0:K) R from ⟨isIntegral_zero,fun v ↦ by simpa [zero_pow finrank_pos.ne'] using rp.le⟩)
      exact ⟨fun j ↦ (coord j).1,fun j ↦ (coord j).2⟩
    rw [← xw,identity]
    let u := Fin.natAdd 2 i
    exact (hb.mul ((((hd.mul (raw x box u)).sub ((raw x box 0).mul (za u))).sub ((raw x box 1).mul (zb u))))).mono
      (by change (9*H^2)*(2*H^2*(9*H^2)+9*H^2*(18*H^2)+9*H^2*(18*H^2)) ≤ _; nlinarith [pow_nonneg hp.le 6])
  have finalCap : (32*5000^3)*H^19 ≤ R^P := by
    dsimp only [H]
    rw [← Real.rpow_natCast (x := R^A),← Real.rpow_mul rp.le,mul_comm A]
    exact cap R hR
  refine ⟨E,nonzero,(homogeneous_linearPullback M hom).totalDegree_le.trans deg,?_,?_⟩
  · intro w hw
    rw [show E = _ from rfl,eval_linearPullback]
    have scale : 1 ≤ 5000*H^6 := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hu)
    have val := homogeneousEval_house hom hp.le (pow_nonneg (zero_le_one.trans scale) _) coeff (M w) (coordinates w hw)
    have comb : (2+d-1).choose d ≤ 32 := (Nat.choose_le_two_pow ..).trans
      (by calc 2^(2+d-1) ≤ 2^5 := Nat.pow_le_pow_right (by decide) (by omega)
               _ = 32 := by decide)
    apply val.mono
    calc
      _ ≤ 32*H*(5000*H^6)^3 := by gcongr; exact_mod_cast comb
      _ = (32*5000^3)*H^19 := by ring
      _ ≤ _ := finalCap
  · intro x hx
    have value (i) := raw x hx.1 i
    have normal : Z x 1 ≠ 0 := hx.2.2.1
    have sp : Z x 0*β = α*Z x 1 :=
      (div_eq_div_iff normal nb).mp (hx.2.2.2.trans slope.symm)
    let v := (β*δ) • ![Z x 2,Z x 3]
    have freeBox : pencilFreeCoordinates σ x ∈ integralBox K 7 R :=
      ⟨fun j ↦ hx.1.1 (σ (j.castAdd 2)),fun j ↦ hx.1.2 (σ (j.castAdd 2))⟩
    have initial := div (Z x) hx.2
    have divV : IsIntegral ℤ (eval v Q / Z x 1) := by
      rw [show v = _ from rfl,hom.eval_smul,mul_div_assoc]
      exact ((hb.1.mul hd.1).pow _).mul initial
    have vm (i : Fin 2) : v i = (β*δ)*Z x (Fin.natAdd 2 i) := by fin_cases i <;> rfl
    refine ⟨(value 1).mono ((mul_le_mul (by norm_num : (9:ℝ) ≤ 32*5000^3) (pow_le_pow_right₀ hu (by decide : 2 ≤ 19))
      (pow_nonneg hp.le _) (by norm_num)).trans finalCap),?_⟩
    rw [show E = _ from rfl,eval_linearPullback]
    apply integralEval_congr_divisor Q (fun m hm ↦ (coeff m hm).1) _ v (Z x 1) (value 1).1 normal
      (fun i ↦ (coordinates _ freeBox i).1) (fun i ↦ (vm i) ▸ (hb.1.mul hd.1).mul (value _).1) _ divV
    intro i
    rw [identity,vm,show (β*(δ*Z x (Fin.natAdd 2 i)-Z x 0*Z a (Fin.natAdd 2 i)-Z x 1*Z b (Fin.natAdd 2 i))-
      β*δ*Z x (Fin.natAdd 2 i))/Z x 1 = -(α*Z a (Fin.natAdd 2 i)+β*Z b (Fin.natAdd 2 i)) by
        apply (div_eq_iff normal).mpr; linear_combination -(Z a (Fin.natAdd 2 i))*sp]
    exact ((ha.1.mul (za _).1).add (hb.1.mul (zb _).1)).neg

end DimensionGrowth
