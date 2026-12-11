/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.BinarySquareOriginalFibres
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilKernelShifts
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.ShortVertexBoxes
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.CubicPolarWidths
import DimensionGrowth.Proofs.Arithmetic.Heights.Lattices.Boxes

/-! Occupied classes of an original-height three-space inside a hyperplane.
The numerator and denominator are both the original Plücker heights. -/
@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.BinaryOutputCoordinates.SquareFrame

private theorem integralFlagClassMultiplicity (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ d≥(1:ℝ),∃ c≥(1:ℝ),∀ U W : Submodule K (Vec K n),U≤W → ∀ B≥(1:ℝ),
      let I := U.mkQ '' ((W : Set _) ∩ integralBox K n B)
      I.Finite ∧ I.ncard*B^(finrank K U)≤c*planeHeight U*(translateSet W 0 ∩ integralBox K n (d*B)).ncard := by
  classical
  obtain ⟨q,qo,c,co,shifts⟩ := subspaceIntegral_shifts K n
  let d := (2:ℝ)^finrank ℚ K*q
  have done : 1≤d := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) qo
  refine ⟨d,done,c,co,?_⟩
  intro U W sub B one
  have bp := zero_lt_one.trans_le one
  obtain ⟨Z,many,fit⟩ := shifts U B one
  have packed : (translateSet W 0 ∩ integralBox K n (d*B)).Finite := (zeroBox_finite (0:Poly K n) (d*B)
    (one_le_mul_of_one_le_of_one_le done one)).subset (fun x hx ↦ ⟨hx.2,map_zero _⟩)
  let I := U.mkQ '' ((W : Set _) ∩ integralBox K n B)
  choose rep good image using fun y : I ↦ y.property
  let f (z : I × Vec K n) := rep z.1+z.2
  have recover (y : I) (h) (hh : h∈Z) : U.mkQ (f (y,h))=y.val := by
    change U.mkQ (rep y+h)=y.val
    rw [map_add,image,show U.mkQ h=0 from (Submodule.Quotient.mk_eq_zero U).mpr (fit h hh).1,add_zero]
  have maps : Set.MapsTo f (Set.univ ×ˢ (Z : Set _)) (translateSet W 0 ∩ integralBox K n (d*B)) := by
    rintro ⟨y,h⟩ ⟨_,hh⟩
    have width (i) : integralWidth (rep y i+h i) (d*B) := by
      rw [show d*B=2^finrank ℚ K*(q*B) from mul_assoc ..]
      exact integralWidth_add_same (by positivity) ⟨(good y).2.1 i,fun v ↦ ((good y).2.2 i v).trans
        (le_mul_of_one_le_left bp.le qo)⟩ ⟨(fit h hh).2.1 i,(fit h hh).2.2 i⟩
    exact ⟨by simpa only [f,translateSet,Set.mem_ofPred_eq,sub_zero] using W.add_mem (good y).1 (sub (fit h hh).1),
      fun i ↦ (width i).1,fun i ↦ (width i).2⟩
  have inj : (Set.univ ×ˢ (Z : Set _)).InjOn f := by
    rintro ⟨x,h⟩ ⟨_,hh⟩ ⟨y,k⟩ ⟨_,hk⟩ eq
    have same : x=y := Subtype.ext ((recover x h hh).symm.trans ((congrArg U.mkQ eq).trans (recover y k hk)))
    subst y
    exact Prod.ext rfl (add_left_cancel eq)
  have upperCard := (Nat.cast_le (α:=ℝ)).mpr (Set.ncard_le_ncard_of_injOn _ maps inj packed)
  rw [Set.ncard_prod,Set.ncard_univ,Nat.card_coe_set_eq,Set.ncard_coe_finset,Nat.cast_mul] at upperCard
  have finite : I.Finite := ((zeroBox_finite (0 : Poly K n) B one).subset
    (show (W:Set _) ∩ integralBox K n B ⊆ zeroBox 0 B from fun x hx ↦ ⟨hx.2,map_zero _⟩)).image U.mkQ
  refine ⟨finite,?_⟩
  calc _ ≤ I.ncard*(c*planeHeight U*Z.card) := mul_le_mul_of_nonneg_left many (Nat.cast_nonneg _)
       _ = (c*planeHeight U)*(I.ncard*Z.card) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left upperCard (mul_nonneg (zero_le_one.trans co) (Height.mulHeight_pos _).le)

/-- When the last minimum of W is within a fixed multiple of the width,
the number of occupied U-classes in W has covolume factor H(U)/H(W). -/
theorem hyperplane_quotientClasses (K : Type) [Field K] [NumberField K] (m : ℕ) (A : ℝ) (ao : 1≤A) :
    ∃ C>(0:ℝ),∀ (U W : Submodule K (Vec K (m+4))),U≤W → finrank K U=3 → finrank K W=m+3 →
      ∀ B≥(1:ℝ),relMinimum W (m+3)≤A*B →
      CardBound (U.mkQ '' ((W : Set _) ∩ integralBox K (m+4) B)) (C*planeHeight U*B^m/planeHeight W) := by
  obtain ⟨d,done,c,co,shifts⟩ := integralFlagClassMultiplicity K (m+4)
  obtain ⟨b,bo,pack⟩ := shortVertexFibreBounds K (m+4) (m+3) A
  have dp := zero_lt_one.trans_le done
  refine ⟨c*b*d^(m+3),by positivity [zero_lt_one.trans_le co,zero_lt_one.trans_le bo],?_⟩
  intro U W sub ru rw' B one last
  have bp := zero_lt_one.trans_le one
  have grow := le_mul_of_one_le_left bp.le done
  have upper := ((pack W rw' (d*B) (one_le_mul_of_one_le_of_one_le done one)
    (last.trans (mul_le_mul_of_nonneg_left grow (zero_le_one.trans ao)))).2 0)
  obtain ⟨finite,cap⟩ := shifts U W sub B one
  rw [ru] at cap
  refine ⟨finite,le_of_mul_le_mul_right (cap.trans ?_) (pow_pos bp 3)⟩
  calc _ ≤ (c*planeHeight U)*(b*(d*B)^(m+3)/planeHeight W) := mul_le_mul_of_nonneg_left upper.2
             (mul_nonneg (zero_le_one.trans co) (Height.mulHeight_pos _).le)
       _ = _ := by rw [mul_pow,pow_add];ring

/-- Without any assumption on the last minimum there is one additional
lower-dimensional term from the original hyperplane lattice. -/
theorem hyperplane_quotientClasses_twoTerms (K : Type) [Field K] [NumberField K] (m : ℕ) :
    ∃ C>(0:ℝ),∀ (U W : Submodule K (Vec K (m+5))),U≤W → finrank K U=3 → finrank K W=m+4 →
      ∀ B≥(1:ℝ),CardBound (U.mkQ '' ((W : Set _) ∩ integralBox K (m+5) B))
        (C*planeHeight U*(B^m+B^(m+1)/planeHeight W)) := by
  obtain ⟨d,done,c,co,shifts⟩ := integralFlagClassMultiplicity K (m+5)
  obtain ⟨b,bo,pack⟩ := subspaceBox_height_count K (m+5)
  have dp := zero_lt_one.trans_le done
  refine ⟨c*b*d^(m+4),by positivity [zero_lt_one.trans_le co,zero_lt_one.trans_le bo],?_⟩
  intro U W sub ru rw' B one
  have bp := zero_lt_one.trans_le one
  have upper := pack W (m+3) rw' 0 (d*B) (one_le_mul_of_one_le_of_one_le done one)
  obtain ⟨finite,cap⟩ := shifts U W sub B one
  rw [ru] at cap
  refine ⟨finite,le_of_mul_le_mul_right (cap.trans ?_) (pow_pos bp 3)⟩
  calc _ ≤ (c*planeHeight U)*(b*((d*B)^(m+3)+(d*B)^(m+4)/planeHeight W)) := mul_le_mul_of_nonneg_left upper.2
             (mul_nonneg (zero_le_one.trans co) (Height.mulHeight_pos _).le)
       _ ≤ (c*planeHeight U)*(b*(d^(m+4)*B^(m+3)+(d*B)^(m+4)/planeHeight W)) := by
             apply mul_le_mul_of_nonneg_left _ (mul_nonneg (zero_le_one.trans co) (Height.mulHeight_pos _).le)
             apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans bo)
             apply add_le_add_left
             rw [mul_pow]
             exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ done (by omega)) (by positivity)
       _ = _ := by rw [mul_pow];simp only [pow_add];ring

end DimensionGrowth.BinaryOutputCoordinates.SquareFrame
