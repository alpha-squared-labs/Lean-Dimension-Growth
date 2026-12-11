/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightOrdinaryData
public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.FifthScaleDifference
public import DimensionGrowth.Proofs.ExponentialSums.PoissonSummation.FifthScaleZeroBox
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.ShiftVertexReduction
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MaskedShiftEstimates
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.VertexDisplacements
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Two fifth-scale ideals on the original ten-coordinate integral box.
The same finite cutoff supplies the deleted-box recovery, zero shift
and all differences whose displacements reduce outside the vertex. -/

@[expose] public noncomputable section
open Module MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth.MovingEightPair

/-- A diagonal bound for every finite cutoff with the ordinary envelope is
enough, including the sharp case η=0. All nonzero differences in the actual
pool reduce to nonvertices by the coefficient-height and short-vertex bounds. -/
theorem ten_zeroBox_of_diagonal (K : Type) [Field K] [NumberField K] (b : ℕ)
    (A M U V η : ℝ) (ao : 1≤A) (mo : 1≤M) (up : 0≤U) (vp : 0≤V) (loss : 0≤η) :
    ∃ C > (0:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ (I J : Ideal (𝓞 K)), I∈primeDyad K (B^(4/5:ℝ)) →
      ∀ (big : J∈primeDyad K (B^(6/5:ℝ))), J≠I →
      letI : J.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field J
      ∀ [Fintype (𝓞 K ⧸ J)] (F : Poly (𝓞 K) 10), F.IsHomogeneous 3 →
      let G := map (algebraMap (𝓞 K) K) F
      largeCoefficients G (M*B^(19/25:ℝ)) → shortFree G (M*B) → map (Ideal.Quotient.mk I) F≠0 →
      geoForm 3 (map (Ideal.Quotient.mk J) F) →
      ∀ (H : Submodule (Alg (𝓞 K ⧸ J)) (Vec (Alg (𝓞 K ⧸ J)) 10)) (O : Set (Vec (Alg (𝓞 K ⧸ J)) 10)),
        admissibleOpen H O b → ordinaryAverage F I J B A U O →
      (∀ f : Vec (𝓞 K) 10 →₀ ℝ, (∀ x∈f.support,∀ i,integralWidth (x i:K) (A*B)) →
        (∀ x,|f x|≤|integralCentered F J x|) → |finiteShiftPair f f 0|/(B^(1/5:ℝ))^10≤V*B^(34/5+2*η)) →
      CardBound (zeroBox G B) (C*B^(8+η)) := by
  let basis := finBasisOfFinrankEq ℤ (𝓞 K) (RingOfIntegers.rank (K:=K))
  obtain ⟨v,vo,B₁,diff⟩ := fifthScaleDifference_inShiftPool K 10 basis A ao
  obtain ⟨B₂,nonvertex⟩ := shiftPool_nonvertex K 10 M mo
  obtain ⟨a,B₃,ap,recover⟩ := fifthScaleZeroBox_from_centered K 10 b (by decide) A ao
  refine ⟨Real.sqrt (v*(U+V))+a,add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) ap,max (max B₁ B₂) (max B₃ 1),?_⟩
  intro B hi I J small big apart
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro _ F hom G coeff free ni geo H O adm mean diag
  obtain ⟨⟨h₁,h₂⟩,h₃,one⟩ := (max_le_iff.trans (and_congr max_le_iff max_le_iff)).mp hi
  have bp := zero_lt_one.trans_le one
  let red := Ideal.Quotient.mk J
  let P := map red F
  let g := fun x : Vec (𝓞 K) 10 ↦ (centered P {y | geomGrid O y} (red ∘ x)).re
  obtain ⟨W,f,unit,rep,inside,support,average⟩ := mean
  have envelope (x) : |f x|≤|integralCentered F J x| := by
    have val : f x=W x*g x := rep x
    rw [val,abs_mul,abs_of_nonneg (unit x).1]
    have bound : |g x| ≤ |integralCentered F J x| := by
      rw [show g x=if geomGrid O (red ∘ x) then integralCentered F J x else 0 from centered_reduction_re J F _ x]
      split <;> simp
    exact (mul_le_mul_of_nonneg_right (unit x).2 (abs_nonneg _)).trans ((one_mul _).le.trans bound)
  obtain ⟨D,zero,pool,difference⟩ := diff B h₁ I small
  have each (h) (hh : h∈D.erase 0) : red ∘ h ∉ vertex P := by
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hh
    have actual := nonvertex B h₂ F (hom.map _) coeff free I small J big apart h (pool mem) ne
    rw [shiftIntegralPolar_map] at actual
    simpa only [vertex,Set.mem_ofPred_eq,shiftIntegralPolar,smul_eq_C_mul] using actual
  let scale := B^(1/5:ℝ)
  have off := average (D.erase 0) (fun _ ht ↦ pool (Finset.mem_of_mem_erase ht)) each
  have on := diag f support envelope
  have softened : U*B^(34/5:ℝ)≤U*B^(34/5+2*η) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one (by linarith)) up
  have avg : (∑ h∈D,|finiteShiftPair f f h|)/scale^10≤(U+V)*B^((10:ℝ)-16/5+2*η) := by
    rw [←Finset.sum_erase_add _ _ zero,add_div,add_mul]
    norm_num only at off ⊢
    exact add_le_add (off.trans softened) on
  have deg := (hom.map (Ideal.Quotient.mk I)).totalDegree_le
  have E := fifthScaleDifference_count (n:=10) bp (zero_le_one.trans vo) (add_nonneg up vp)
    (difference F f ni deg support) avg
  apply (recover B h₃ I J small big F H O ni deg geo adm W f unit rep inside support).weaken
  have widening : B^(8:ℝ)≤B^(8+η) := Real.rpow_le_rpow_of_exponent_le one (by linarith)
  rw [add_mul]
  norm_num only at E ⊢
  exact add_le_add E (mul_le_mul_of_nonneg_left widening ap.le)

/-- A raw count at the same large ideal as the ordinary estimate closes the
ten-coordinate diagonal. The logarithm in this count costs any positive ε. -/
theorem ten_zeroBox_of_ordinary (K : Type) [Field K] [NumberField K] (b : ℕ)
    (A M U R ε : ℝ) (ao : 1≤A) (mo : 1≤M) (up : 0≤U) (rp : 0≤R) (ep : 0<ε) :
    ∃ C > (0:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ (I J : Ideal (𝓞 K)), I∈primeDyad K (B^(4/5:ℝ)) →
      ∀ (big : J∈primeDyad K (B^(6/5:ℝ))), J≠I →
      letI : J.IsMaximal := big.2.1.isMaximal big.1
      letI := Ideal.Quotient.field J
      ∀ [Fintype (𝓞 K ⧸ J)] (F : Poly (𝓞 K) 10), F.IsHomogeneous 3 →
      let G := map (algebraMap (𝓞 K) K) F
      largeCoefficients G (M*B^(19/25:ℝ)) → shortFree G (M*B) → map (Ideal.Quotient.mk I) F≠0 →
      geoForm 3 (map (Ideal.Quotient.mk J) F) →
      ∀ (H : Submodule (Alg (𝓞 K ⧸ J)) (Vec (Alg (𝓞 K ⧸ J)) 10)) (O : Set (Vec (Alg (𝓞 K ⧸ J)) 10)),
        admissibleOpen H O b → ordinaryAverage F I J B A U O →
      CardBound {x∈physicalShiftBox K 10 (A*B) | eval x F∈J}
        (R*B^10*Real.log (B^(6/5:ℝ))/(B^(6/5:ℝ))) →
      CardBound (zeroBox G B) (C*B^(8+ε)) := by
  let c := R+((3:ℝ)^finrank ℚ K*A)^10
  have cp : 0≤c := add_nonneg rp (by positivity)
  let V := c*((6/5:ℝ)/(2*ε))
  have vp : 0≤V := mul_nonneg cp (by positivity)
  obtain ⟨C,cpp,B₁,finish⟩ := ten_zeroBox_of_diagonal K b A M U V ε ao mo up vp ep.le
  refine ⟨C,cpp,max B₁ 3,?_⟩
  intro B hi I J small big apart
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro _ F hom G coeff free ni geo H O adm mean raw
  obtain ⟨main,three⟩ := max_le_iff.mp hi
  have one : 1≤B := by linarith
  have bp := zero_lt_one.trans_le one
  let q := B^(6/5:ℝ)
  have lower : B≤q := by
    simpa [q] using Real.rpow_le_rpow_of_exponent_le one (by norm_num : (1:ℝ)≤6/5)
  have qo := one.trans lower
  have logOne : 1≤Real.log q := (Real.le_log_iff_exp_le (zero_lt_one.trans_le qo)).mpr
    (Real.exp_one_lt_three.le.trans (three.trans lower))
  apply finish B main I J small big apart F hom coeff free ni geo H O adm mean
  intro f supp env
  have diag : |finiteShiftPair f f 0|≤c*B^10*Real.log q/q := by
    simpa [c] using maskedShiftPair_diagonal_of_raw F J (Q:=q) (M:=1) one ao qo logOne big.2.2.1
      (by norm_num) raw f f (fun x hx ↦ ⟨fun i ↦ (supp x hx i).1,fun i ↦ (supp x hx i).2⟩)
      (fun x ↦ by simpa using env x) (fun x ↦ by simpa using env x)
  have scalar : B^10/(q*(B^(1/5:ℝ))^10)≤B^(34/5:ℝ) := by
    have h := vertexDiagonal_exponent (n:=10) (s:=10) (θ:=1/5) one
      (show B^(1+1/5:ℝ)≤q by dsimp [q]; norm_num) (by norm_num)
    norm_num at h
    exact h
  have logBound : Real.log q≤((6/5:ℝ)/(2*ε))*B^(2*ε) := by
    dsimp [q]
    rw [Real.log_rpow bp]
    exact (mul_le_mul_of_nonneg_left (Real.log_le_rpow_div bp.le (by positivity : 0<2*ε))
      (by norm_num : 0≤(6/5:ℝ))).trans_eq (by ring)
  calc
    _ ≤ c*B^10*Real.log q/q/(B^(1/5:ℝ))^10 := div_le_div_of_nonneg_right diag (by positivity)
    _ = c*(B^10/(q*(B^(1/5:ℝ))^10))*Real.log q := by ring
    _ ≤ (c*B^(34/5:ℝ))*(((6/5:ℝ)/(2*ε))*B^(2*ε)) := mul_le_mul
      (mul_le_mul_of_nonneg_left scalar cp) logBound (zero_le_one.trans logOne) (by positivity)
    _ = V*B^(34/5+2*ε) := by rw [Real.rpow_add bp]; dsimp [V]; ring

end DimensionGrowth.MovingEightPair
