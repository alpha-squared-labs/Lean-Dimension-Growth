/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.InvariantSectionPolars
public import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.RectangularWidths

/-! Counting the actual quotient images off an invariant hyperplane,
in the original integral box of the two-direction argument. -/

public noncomputable section
open Module MvPolynomial
open scoped BigOperators
namespace DimensionGrowth

/-- The first application of the divisor estimate in `Claim.twoShortDirections`. Both the
quotient and the removed hyperplane live in the original coordinates.
The constant is chosen before the cubic, either subspace, and the box.
For bounded box widths the ambient integral box supplies the bound. -/
theorem twoShortDirections_quotientImages (lattice : Claim.latticeMinima)
    (flag : Claim.divisibilityOnFlag) (K : Type) [Field K] [NumberField K]
    (n : ℕ) (hn : 3 ≤ n) (A η : ℝ) (hA : 1 ≤ A) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly K n) (H E D : Submodule K (Vec K n)) (B : ℝ),
      geoForm 3 F → 2 ≤ B → coeffHeight F ≤ A*B^A → invariantSection F H E →
      shortFree F B → D ≤ E → finrank K D = 2 →
      relMinimum D 1 * relMinimum D 2 ≤ A*B →
      CardBound (D.mkQ '' {x | x ∉ H ∧ x ∈ zeroBox F B})
        (C * planeHeight D * B^((n:ℝ)-3+η)) := by
  classical
  let V : Submodule K (Vec K n) := ⊤
  obtain ⟨L,hL,minima⟩ := lattice K n
  obtain ⟨U,hU,normalHeight⟩ := invariantSection_hyperplaneHeight K n (by omega)
  let M := max (A+1) (max (L*A) (max (U*A) (planeHeight V)))
  have expM : A+1 ≤ M := le_max_left ..
  have planeM : L*A ≤ M := (le_max_left ..).trans (le_max_right ..)
  have normalM : U*A ≤ M := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have topM : planeHeight V ≤ M := (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  have oneM : 1 ≤ M := by linarith
  obtain ⟨c,images⟩ := flag K n 3 M η oneM hη
  let T := ((3:ℝ)^finrank ℚ K)^n * (4*A)^n
  let C := max (max 1 c) T
  have oneC : 1 ≤ C := (le_max_left ..).trans (le_max_left ..)
  have posC : 0 < C := zero_lt_one.trans_le oneC
  refine ⟨C,posC,?_⟩
  intro F H E D B cubic hB coeff inv free sub dim prod
  have unit : 1 ≤ B := by linarith
  have pos : 0 < B := zero_lt_one.trans_le unit
  have dUnit : 1 ≤ planeHeight D := Height.one_le_mulHeight _
  by_cases large : 4*A ≤ B
  · obtain ⟨w,hw,box,out⟩ := twoShortPlane_nonvertex D dim pos.le large prod free
    have jH := normalHeight F H E w B cubic.1 inv (sub hw) out unit box
    have jD := (minima D).1
    rw [dim] at jD
    simp [Fin.prod_univ_succ] at jD
    have bM : B ≤ B^M := by simpa using (Real.rpow_le_rpow_of_exponent_le unit oneM)
    have hNormal : planeHeight H ≤ M*B^M := calc
      _ ≤ U*(A*B^A)*B := jH.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left coeff hU.le) pos.le)
      _ = (U*A)*B^(A+1) := by rw [Real.rpow_add_one pos.ne']; ring
      _ ≤ _ := mul_le_mul normalM (Real.rpow_le_rpow_of_exponent_le unit expM)
        (Real.rpow_nonneg pos.le _) (zero_le_one.trans oneM)
    have hPlane : planeHeight D ≤ M*B^M := calc
      _ ≤ L*(A*B) := jD.trans (mul_le_mul_of_nonneg_left prod (zero_le_one.trans hL))
      _ = (L*A)*B := (mul_assoc ..).symm
      _ ≤ _ := mul_le_mul planeM bM pos.le (zero_le_one.trans oneM)
    have hCoeff : coeffHeight F ≤ M*B^M :=
      coeff.trans (mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le unit (by linarith))
        (Real.rpow_nonneg pos.le _) (zero_le_one.trans oneM))
    have hTop := topM.trans (le_mul_of_one_le_right (zero_le_one.trans oneM) (unit.trans bM))
    have rankV : finrank K V = n := by simp [V]
    have htrans : ¬ V ≤ H := by
      intro contained
      have full : H = V := top_unique contained
      have codim := inv.1
      rw [full,rankV] at codim
      omega
    obtain ⟨x,hx,nonzero⟩ := cubic_proper_on_hyperplane cubic H inv.1
    have counted := images V H D F B hB (le_inf le_top (sub.trans inv.2.1)) inv.1 htrans
      hTop hNormal hPlane cubic.1 hCoeff ⟨x,⟨Submodule.mem_top,hx⟩,nonzero⟩
      (fun x hx v hv ↦ inv.2.2 x hx.2 v (sub hv))
    rw [rankV,dim] at counted
    have cc : c ≤ C := (le_max_right ..).trans (le_max_left ..)
    apply CardBound.weaken (by simpa [V,show (n:ℝ)-2-1 = n-3 by ring] using counted)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cc (zero_le_one.trans dUnit))
      (Real.rpow_nonneg pos.le _)
  · let S := {x : Vec K n | x ∉ H ∧ x ∈ zeroBox F B}
    have ambient := supportedIntegralBox_count K (Finset.univ : Finset (Fin n))
      (W := 4*A) (by linarith)
    have subset : S ⊆ {x ∈ integralBox K n (4*A) | ∀ i ∉ (Finset.univ : Finset (Fin n)), x i = 0} := by
      intro x hx
      exact ⟨⟨hx.2.1.1,fun i v ↦ (hx.2.1.2 i v).trans (le_of_not_ge large)⟩, by simp⟩
    have small : CardBound S T := ⟨ambient.1.subset subset,
      (Nat.cast_le.mpr (Set.ncard_le_ncard subset ambient.1)).trans (by simpa [T] using ambient.2)⟩
    have exponent : 0 ≤ (n:ℝ)-3+η := by
      have ambientDim : (3:ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have cost : C ≤ C * planeHeight D * B^((n:ℝ)-3+η) :=
      (le_mul_of_one_le_right posC.le dUnit).trans (le_mul_of_one_le_right (by positivity)
        (Real.one_le_rpow unit exponent))
    exact ⟨small.1.image _,(Nat.cast_le.mpr (Set.ncard_image_le small.1)).trans
      (small.2.trans ((le_max_right ..).trans cost))⟩

end DimensionGrowth
