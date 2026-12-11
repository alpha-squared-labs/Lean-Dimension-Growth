/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOddBinaryLevel
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFive.NineRankFiveProductLevel
import DimensionGrowth.Proofs.Arithmetic.Divisibility.DilationPrimeAvoidance
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricPhysicalPairBound
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricRegularRadicalSystem

/-! A rank-five radical polar independent of the first normal coordinate
leaves an affine binary quadric of possible parallel torus lines. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth
open Pencil

private theorem binaryQuadric_level_card {k : Type} [Field k] [Fintype k] (P : Poly k 2)
    (hom : P.IsHomogeneous 2) (nz : P≠0) (μ : k) :
    (Finset.univ.filter fun t : Vec k 2 ↦ eval t P=μ).card≤2*Fintype.card k := by
  have origin : eval 0 P=0 := by rw [eval_zero];exact hom.coeff_eq_zero (by simp)
  have nonconstant : P-C μ≠0 := by
    intro vanish
    have eq := sub_eq_zero.mp vanish
    rw [eq,eval_C] at origin
    exact nz (eq.trans (origin ▸ C_0))
  have lim := injectiveGrid_zeroCount (n:=1) (id : k → k) Function.injective_id rfl Fintype.card_pos (P-C μ) nonconstant
  have deg : (P-C μ).totalDegree≤2 := (totalDegree_sub ..).trans (max_le hom.totalDegree_le (by simp))
  simpa only [Function.id_comp,map_sub,eval_C,sub_eq_zero,pow_one] using lim.trans (Nat.mul_le_mul_right _ deg)

theorem nineRankFive_binaryRegular_rows (projection : Claim.projectScalarStrata) :
    ∃ (A : ℝ) (b p₀ : ℕ),0≤A ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],p₀<ringChar k →
      ∀ (F : Poly k 9), F.IsHomogeneous 3 → ∀ (M : Mat k 6),M.IsSymm → M.rank=5 →
      ∀ (B : Fin 6 → Poly k 3), (∀ i,(B i).IsHomogeneous 2) →
      ∀ (a : M.mulVecLin.ker),a≠0 → ∀ (P : Poly k 2), P.IsHomogeneous 2 → P≠0 → (∀ t,eval t (quadricRadicalOutputMap M B a)=eval (Fin.tail t) P) →
      ∀ (C : Poly k 3),C.IsHomogeneous 3 →
      (∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun z ↦ eval z C) x t) →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (fun z : Vec k (9+9) ↦
        quadricRegularCentreScalarPiece F {t : Vec k 3 | t 0≠0} ψ
          (front (n:=3) (front (n:=9) z)) (front (n:=3) (back (m:=9) z))
          (back (m:=6) (front (n:=9) z)) (back (m:=6) (back (m:=9) z))) A b := by
  obtain ⟨K,p,kp,pair⟩ := quadricOddTorus_binaryLevelSum 6
  obtain ⟨A,b,p',ap,rows⟩ := nineRegular_selectedPhysicalRows projection K kp.le
  refine ⟨A,b,max p p',ap,?_⟩
  intro k _ _ _ _ char F hom M sym rank B bh a na P pHom pn output C ch model ψ nt
  let T (z : Vec k (9+9)) (s : Vec k 2) := quadricPhysicalPair F ψ (front z) (back z) s
  have size (z : Vec k (9+9)) (s : Vec k 2) : ‖T z s‖≤K*residueSize k^(5:ℝ) := by
    by_cases good : s 0*s 1*(s 0+s 1)≠0
    swap
    · change ‖quadricPhysicalPair F ψ (front z) (back z) s‖≤_
      rw [quadricPhysicalPair,ite_eq_right good,norm_zero]
      exact mul_nonneg kp.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    let h := front (n:=9) z
    let w := back (m:=9) z
    let σ := s 0+s 1
    let ρ := s 1/σ
    let f := w+(σ*ρ*(1-ρ)) • gradientAt F h
    let v := front (m:=6) (n:=3) f
    let l := back (m:=6) (n:=3) f
    let j := back (m:=6) (n:=3) h
    let μ := -(a.val ⬝ᵥ v)/σ
    have den : σ≠0 := right_ne_zero_of_mul good
    let Y := Finset.univ.filter (fun z : Vec k 2 ↦ eval z P=μ)
    have compat (t : Vec k 3) : v+σ • quadricZeroCentreOutputs B t∈M.mulVecLin.range ↔ Fin.tail t∈Y := by
      simp only [Y,Finset.mem_filter,Finset.mem_univ,true_and]
      rw [quadricRankFive_image_iff_radical M sym rank a na,dotProduct_add,dotProduct_smul,smul_eq_mul,
        ←quadricRadicalOutput_eval,output]
      change _ ↔ _ = -(a.val ⬝ᵥ v)/σ
      rw [eq_div_iff den]
      constructor <;> intro g <;> linear_combination g
    have est := pair k ((le_max_left ..).trans_lt char) F M sym (rank ▸ by decide) B bh C ch model
      σ den v l (-(ρ*j 0)) ((1-ρ)*j 0) Y (binaryQuadric_level_card P pHom pn μ) compat ψ nt
    rw [rank] at est
    norm_num at est
    rw [show (5:ℝ)=((5:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    change ‖quadricPhysicalPair F ψ h w s‖≤_
    rw [quadricPhysicalPair_centre hom ψ h w s good,norm_mul,AddChar.norm_apply,one_mul]
    exact est
  have bound := rows k ((le_max_right ..).trans_lt char) F hom ψ nt T (fun _ _ ↦ Or.inr rfl) size
  simpa only [T,quadricPhysical_regularAverage] using bound

end DimensionGrowth
