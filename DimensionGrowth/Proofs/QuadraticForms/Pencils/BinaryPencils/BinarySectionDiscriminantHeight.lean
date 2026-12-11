/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.BinaryPencils.BinarySectionDiscriminant
public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.FullOutput.BinaryOutputBorderHeight
import Mathlib.NumberTheory.Height.MvPolynomial

/-! Original height of the binary discriminant, obtained by applying
the quadratic height bound for a bordered determinant twice. -/

public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth

private def borderCoordinatePolynomial (K ι α β : Type) [CommRing K]
    (A : ι → Fin 3 → α) (M : ι → Fin 3 → Fin 3 → β) (t : ι) : MvPolynomial (α × β) K :=
  ∑ i : Fin 3, ∑ j : Fin 3, C ((-1:K)^(i.val+j.val)) *
    (let E (h : Fin 3) (x y : Fin 2) : MvPolynomial (α × β) K :=
        X (A t h,M t (binaryComplementPair i x) (binaryComplementPair j y))
     E i 0 0 * E j 1 1 - E i 0 1 * E j 1 0)

/-- Arbitrarily many fixed coordinate selections share one quadratic
height bound, with separate degrees two in the normal and the matrix. -/
theorem binaryBorder_familyHeight (K ι α β : Type) [Field K] [NumberField K] [Fintype ι]
    [Fintype α] [Fintype β] (A : ι → Fin 3 → α) (M : ι → Fin 3 → Fin 3 → β) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : α → K) (h : β → K),
      Height.mulHeight (fun t ↦ binaryBorder (a ∘ A t) (Matrix.of fun i j ↦ h (M t i j))) ≤
        C*(Height.mulHeight a * Height.mulHeight h)^2 := by
  let D := borderCoordinatePolynomial K ι α β A M
  have hom (t) : (D t).IsHomogeneous 2 :=
    IsHomogeneous.sum _ _ _ fun _ _ ↦ IsHomogeneous.sum _ _ _ fun _ _ ↦
      IsHomogeneous.C_mul (IsHomogeneous.sub
        ((isHomogeneous_X K _).mul (isHomogeneous_X K _)) ((isHomogeneous_X K _).mul (isHomogeneous_X K _))) _
  obtain ⟨C,hC,upper⟩ := Height.mulHeight_eval_le' hom
  refine ⟨C,hC,?_⟩
  intro a h
  let v (t : α × β) := a t.1 * h t.2
  have equal (t) : eval v (D t) = binaryBorder (a ∘ A t) (Matrix.of fun i j ↦ h (M t i j)) := by
    simp only [D,borderCoordinatePolynomial,binaryBorder,map_sum,map_mul,map_sub,eval_C,eval_X,v,
      Matrix.det_fin_two,Matrix.submatrix_apply,Matrix.of_apply,Function.comp_apply]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [← funext equal]
  exact (upper v).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Height.mulHeight_pos _).le (segreHeight_le a h) 2) hC.le)

private abbrev PolarSample := Fin 3 ⊕ (Fin 3 × Fin 3)
private def polarSampleVector (K : Type) [Field K] : PolarSample → Vec K 3
  | .inl i => Pi.single i 1
  | .inr (i,j) => Pi.single i 1 + Pi.single j 1

private theorem polarSamples_height (K γ : Type) [Field K] [NumberField K] [Fintype γ] :
    ∃ C : ℝ, 0 < C ∧ ∀ q : γ × PolarSample → K,
      Height.mulHeight (fun t : γ × Fin 3 × Fin 3 ↦
        q (t.1,.inr t.2) - q (t.1,.inl t.2.1) - q (t.1,.inl t.2.2)) ≤ C*Height.mulHeight q := by
  let L (t : γ × Fin 3 × Fin 3) : MvPolynomial (γ × PolarSample) K :=
    X (t.1,.inr t.2) - X (t.1,.inl t.2.1) - X (t.1,.inl t.2.2)
  have hom (t) : (L t).IsHomogeneous 1 := ((isHomogeneous_X K _).sub (isHomogeneous_X K _)).sub (isHomogeneous_X K _)
  obtain ⟨C,hC,bound⟩ := Height.mulHeight_eval_le' hom
  exact ⟨C,hC,fun q ↦ by simpa [L] using bound q⟩

/-- The same projective bound controls every original three-column
selection, including degenerate selections. -/
theorem squarefreeBinary_sectionDiscriminantHeight (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : Vec K n) (F : Poly K n), F.IsHomogeneous 3 →
      Height.mulHeight (sectionBorderDiscriminant a F) ≤ C*(Height.mulHeight a)^6*(coeffHeight F)^4 := by
  classical
  let γ := Fin 3 → Fin n
  let σ := γ × PolarSample
  let μ := σ × Fin 3 × Fin 3
  let test (t : μ) := ((aeval (R := K) (binaryColumnMap t.1.1 (polarSampleVector K t.1.2))).toLinearMap).comp
    ((pderiv (t.1.1 t.2.1)).toLinearMap.comp (pderiv (t.1.1 t.2.2)).toLinearMap)
  obtain ⟨D,hD,tests⟩ := fixedPolynomialFunctionals_height test 3
  obtain ⟨C₁,h₁,inner⟩ := binaryBorder_familyHeight K σ (Fin n) μ (fun t ↦ t.1) (fun t i j ↦ (t,i,j))
  obtain ⟨C₂,h₂,polarHeight⟩ := polarSamples_height K γ
  obtain ⟨C₃,h₃,outer⟩ := binaryBorder_familyHeight K γ (Fin n) (γ × Fin 3 × Fin 3) id (fun d i j ↦ (d,i,j))
  refine ⟨C₃*(C₂*C₁*D^2)^2,mul_pos h₃ (pow_pos (mul_pos (mul_pos h₂ h₁)
    (pow_pos (zero_lt_one.trans_le hD) _)) _),?_⟩
  intro a F cubic
  let t (m : μ) := test m F
  let q (s : σ) := sectionBorderQuadratic a F s.1 (polarSampleVector K s.2)
  let M (j : γ × Fin 3 × Fin 3) := LinearMap.BilinForm.toMatrix' (sectionBorderQuadratic a F j.1).polarBilin j.2.1 j.2.2
  have hq : Height.mulHeight q ≤ C₁*(Height.mulHeight a*Height.mulHeight t)^2 := by
    have eq (s : σ) : q s = binaryBorder (a ∘ s.1) (Matrix.of fun i j ↦ t (s,i,j)) := by
      rw [show q s = _ from binaryBorderQuadratic_apply _ _ _,sectionHessianEntry_apply cubic]
      rfl
    rw [funext eq]
    exact inner a t
  have hm : Height.mulHeight M ≤ C₂*Height.mulHeight q := polarHeight q
  have hs : Height.mulHeight (sectionBorderDiscriminant a F) ≤ C₃*(Height.mulHeight a*Height.mulHeight M)^2 :=
    outer a M
  have ht : Height.mulHeight t ≤ D*coeffHeight F := tests F cubic.totalDegree_le
  calc
    _ ≤ C₃*(Height.mulHeight a*(C₂*(C₁*(Height.mulHeight a*(D*coeffHeight F))^2)))^2 := by
      refine hs.trans ?_
      gcongr
      exact hm.trans (mul_le_mul_of_nonneg_left (hq.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg (Height.mulHeight_pos _).le (Height.mulHeight_pos _).le)
          (mul_le_mul_of_nonneg_left ht (Height.mulHeight_pos _).le) _) h₁.le)) h₂.le)
    _ = _ := by ring

/-- One original hyperplane normal simultaneously controls the hyperplane
height and identifies the sixth power of the section Plücker height. -/
theorem squarefreeBinary_pluckerDiscriminant {K : Type} [Field K] [NumberField K] {n : ℕ}
    {F : Poly K n} {S H : Submodule K (Vec K n)} (cubic : F.IsHomogeneous 3) (sh : S ≤ H)
    (dim : finrank K H + 1 = n) (binary : binarySquarefreeOn F S H) :
    ∃ a : Vec K n, Height.mulHeight a ≤ planeHeight H ∧
      Height.mulHeight (sectionBorderDiscriminant a F) = planeHeight S^6 := by
  obtain ⟨L,G,sur,sq,ghom,_,kerL,val⟩ := binary
  obtain ⟨a,B,_,short,ka,extension,onto,ker⟩ := binaryHyperplane_quotientFrame H S sh dim L sur kerL
  let W := prependFlagRow a B
  have ind : LinearIndependent K W.row := linearIndependent_iff_card_eq_finrank_span.mpr
    (by rw [Set.finrank, W.finrank_span_range_row,Matrix.mulVec_surjective_iff_rank_eq_card.mp onto])
  have orig : planeHeight S = Height.mulHeight (rowMinor W) :=
    (congrArg planeHeight (Submodule.ext ker : LinearMap.ker W.mulVecLin = S)).symm.trans (commonKernel_planeHeight W ind)
  obtain ⟨δ,nδ,values⟩ := squarefreeBinary_sectionIdentity a B F G cubic ghom sq fun x hx ↦
    (val ⟨x,(ka x).mp hx⟩).trans (congrArg (fun z ↦ eval z G) (extension ⟨x,(ka x).mp hx⟩).symm)
  refine ⟨a,short,?_⟩
  rw [show sectionBorderDiscriminant a F = δ • (rowMinor W)^6 from funext values,
    Height.mulHeight_smul_eq_mulHeight _ nδ,Height.mulHeight_pow,← orig]

/-- The second inequality of `Claim.transverseDeterminant`. The quotient and the hyperplane
remain the ones carried by the original flag over the fixed number field. -/
theorem squarefreeBinary_sectionHeight (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Poly K n) (S H : Submodule K (Vec K n)), F.IsHomogeneous 3 →
      S ≤ H → finrank K H + 1 = n → binarySquarefreeOn F S H →
      planeHeight S ≤ C*coeffHeight F^(2/3:ℝ)*planeHeight H := by
  obtain ⟨D,hD,bound⟩ := squarefreeBinary_sectionDiscriminantHeight K n
  refine ⟨D^(1/6:ℝ),Real.rpow_pos_of_pos hD _,?_⟩
  intro F S H cubic sh dim binary
  obtain ⟨a,short,orig⟩ := squarefreeBinary_pluckerDiscriminant cubic sh dim binary
  have ht := bound a F cubic
  rw [orig] at ht
  have pf : 0 < coeffHeight F := Height.mulHeight_pos _
  have ph : 0 < planeHeight H := Height.mulHeight_pos _
  apply le_of_pow_le_pow_left₀ (by decide : 6 ≠ 0)
    (mul_nonneg (mul_nonneg (Real.rpow_nonneg hD.le _) (Real.rpow_nonneg pf.le _)) ph.le)
  calc _ ≤ D*(Height.mulHeight a)^6*(coeffHeight F)^4 := ht
       _ ≤ D*(planeHeight H)^6*(coeffHeight F)^4 := by gcongr
       _ = _ := by
         rw [mul_pow,mul_pow,← Real.rpow_mul_natCast hD.le,
           ← Real.rpow_mul_natCast pf.le]
         norm_num
         ring

end DimensionGrowth
