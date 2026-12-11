/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Arithmetic.Divisibility.RectangularDivisibilityGrid
public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricHeights
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections
import DimensionGrowth.Proofs.Arithmetic.Divisibility.DenominatorValues
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCubicHeights

/-! A homogeneous divisor condition on the affine slope chart. The
exceptional zero values are counted in the same two-parameter grid.
The field is fixed before any coefficients or slopes are chosen. -/

public noncomputable section
open MvPolynomial NumberField Module
namespace DimensionGrowth

/-- Count field elements with bounded house that divide a fixed nonzero
algebraic integer. The exponent is measured in the original width. -/
theorem integralFieldDivisors (K : Type) [Field K] [NumberField K] (P η : ℝ) (hP : 1 ≤ P) (hη : 0 < η) :
    ∃ c > (0:ℝ), ∀ R ≥ (2:ℝ), ∀ a : K, a ≠ 0 → HouseBound a (R^P) →
      CardBound {l : K | l ≠ 0 ∧ HouseBound l (R^P) ∧ IsIntegral ℤ (a/l)} (c*R^η) := by
  let D := finrank ℚ K
  have pp := zero_lt_one.trans_le hP
  obtain ⟨c,hc,count⟩ := boundedElementDivisors D D (div_pos hη pp)
  refine ⟨c,hc,?_⟩
  intro R hR a nonzero bound
  let T := R^P
  let a' : 𝓞 K := ⟨a,bound.1⟩
  have ru : 1 ≤ R := by linarith
  have big : 2 ≤ T := hR.trans ((Real.rpow_one R).symm.le.trans (Real.rpow_le_rpow_of_exponent_le ru hP))
  have norm := span_absNorm_le_of_house (le_refl D) a' (by linarith : 1 ≤ T) bound.2
  have divisors := count K le_rfl a' (fun z ↦ nonzero (congrArg Subtype.val z)) T big norm
  let Z := {x : 𝓞 K | x ∣ a' ∧ ∀ v : InfinitePlace K, v (x:K) ≤ T}
  have image : CardBound (Subtype.val '' Z : Set K) (c*T^(η/P)) :=
    ⟨divisors.1.image _,(Nat.cast_le.mpr (Set.ncard_image_le divisors.1)).trans divisors.2⟩
  have power : T^(η/P) = R^η := by rw [← Real.rpow_mul (by linarith : 0 ≤ R)]; congr 1; field_simp
  rw [← power]
  apply image.subset
  rintro l ⟨nl,hl,iq⟩
  refine ⟨⟨l,hl.1⟩,⟨⟨⟨a/l,iq⟩,?_⟩,hl.2⟩,rfl⟩
  exact Subtype.ext (mul_div_cancel₀ a nl).symm

/-- Counting the actual *distinct* light four-tuples. Fixing the two
middle coordinates leaves a divisor when the initial form is nonzero.
At its zeros one parameter width pays for the free normal coordinate. -/
theorem pencilDivisorGrid (K : Type) [Field K] [NumberField K] (A η : ℝ) (hA : 1 ≤ A) (hη : 0 < η) :
    ∃ c > (0:ℝ), ∀ (R U : ℝ), 2 ≤ R → 1 ≤ U → U ≤ R^A →
      ∀ (β t : K) (Q : Poly K 2) (d : ℕ), β ≠ 0 → HouseBound β (R^A) →
      Q ≠ 0 → Q.IsHomogeneous d → d ≤ 3 → (∀ m ∈ Q.support, HouseBound (Q.coeff m) (R^A)) →
      ∀ S : Set (Vec K 4), (∀ y ∈ S, (∀ i : Fin 3, integralWidth (y i.succ) U) ∧
        y 1 ≠ 0 ∧ y 0/y 1 = t ∧ IsIntegral ℤ (eval (β • ![y 2,y 3]) Q / y 1)) →
      CardBound S (c*R^η*U^2) := by
  classical
  obtain ⟨P,hP,cap⟩ := constant_times_power_bound 32 (7*A)
  let E := max P A
  have ue : 1 ≤ E := hA.trans (le_max_right ..)
  obtain ⟨C,hC,divisors⟩ := integralFieldDivisors K E η ue hη
  obtain ⟨D,hD,grids⟩ := rectangularFibre_count K 2 3
  let M := max 1 C
  have mu : 1 ≤ M := le_max_left ..
  refine ⟨D*M,mul_pos (zero_lt_one.trans_le hD) (zero_lt_one.trans_le mu),?_⟩
  intro R U hR hU capU β t Q d nb hb nq hom deg coeffs S points
  have ru : 1 ≤ R := by linarith
  have rp := zero_lt_one.trans_le ru
  have up := zero_lt_one.trans_le hU
  let H := R^A
  have hu : 1 ≤ H := Real.one_le_rpow ru (zero_le_one.trans hA)
  have grow : H ≤ R^E := Real.rpow_le_rpow_of_exponent_le ru (le_max_right ..)
  let T := fun _ : Fin 3 ↦ U
  let V := M*R^η
  let X := Fin.tail '' S
  have box : X ⊆ rectBox T := by rintro _ ⟨y,hy,rfl⟩; exact (points y hy).1
  have grid := grids X T U V hU (one_le_mul_of_one_le_of_one_le mu (Real.one_le_rpow ru hη.le))
    (fun _ ↦ le_rfl) box Q nq (hom.totalDegree_le.trans deg) (by
    intro z hz nz
    let a := eval (β • z) Q
    have na : a ≠ 0 := by rw [show a = β^d*eval z Q from hom.eval_smul ..]; exact mul_ne_zero (pow_ne_zero _ nb) nz
    have val := homogeneousEval_house hom (zero_le_one.trans hu) (show 0 ≤ (H*H)^d by positivity)
      coeffs (β • z) (fun i ↦ hb.mul ((HouseBound.of_width (hz i) hU).mono capU))
    have comb : (2+d-1).choose d ≤ 32 := (Nat.choose_le_two_pow ..).trans
      (by calc 2^(2+d-1) ≤ 2^5 := Nat.pow_le_pow_right (by decide) (by omega)
               _ = 32 := by decide)
    have size : HouseBound a (R^E) := val.mono (calc
      _ ≤ 32 * H * (H*H)^3 := by
        gcongr
        · exact_mod_cast comb
        · exact one_le_mul_of_one_le_of_one_le hu hu
      _ = 32 * R^(7*A) := by dsimp [H]; rw [mul_comm (7:ℝ) A,Real.rpow_mul rp.le,Real.rpow_ofNat]; ring
      _ ≤ _ := (cap R hR).trans (Real.rpow_le_rpow_of_exponent_le ru (le_max_left ..)))
    apply ((divisors R hR a na size).subset (S := {l : K | Fin.cons l z ∈ X}) ?_).weaken
    · exact mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg rp.le _)
    · rintro l ⟨y,hy,eq⟩
      obtain ⟨fit,nl,slope,div⟩ := points y hy
      have head : y 1 = l := congrFun eq 0
      have pair : ![y 2,y 3] = z := by ext i; fin_cases i <;> first | exact congrFun eq 1 | exact congrFun eq 2
      rw [← head]
      exact ⟨nl,(HouseBound.of_width (fit 0) hU).mono (capU.trans grow),by simpa only [a,pair] using div⟩)
  have inj : S.InjOn Fin.tail := by
    intro x hx y hy same
    obtain ⟨_,nx,sx,_⟩ := points x hx
    obtain ⟨_,ny,sy,_⟩ := points y hy
    have right : x 1 = y 1 := congrFun same 0
    funext i
    cases i using Fin.cases with
    | zero => rw [(div_eq_iff nx).mp sx,(div_eq_iff ny).mp sy,right]
    | succ j => exact congrFun same j
  have maps : Set.MapsTo Fin.tail S X := fun x hx ↦ ⟨x,hx,rfl⟩
  refine ⟨Set.Finite.of_injOn maps inj grid.1,((Nat.cast_le.mpr
    (Set.ncard_le_ncard_of_injOn _ maps inj grid.1)).trans grid.2).trans_eq ?_⟩
  simp only [T,Fin.prod_const,V]
  field_simp

end DimensionGrowth
