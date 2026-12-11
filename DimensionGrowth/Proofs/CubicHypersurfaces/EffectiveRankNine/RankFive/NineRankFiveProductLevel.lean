/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOddProductLevel
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularPhysicalPairs
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricPhysicalPairBound
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricRegularRadicalSystem
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.QuadraticEndpointCrossRank

/-! The full regular-centre term in a rank-five ground block whose
radical quadric is the product of the first two normal coordinates. -/

public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth
open Pencil

theorem quadricRankFive_image_iff_radical {k : Type} [Field k]
    (M : Mat k 6) (sym : M.IsSymm) (rank : M.rank=5) (c : M.mulVecLin.ker) (nc : c≠0) (w : Vec k 6) :
    w∈M.mulVecLin.range ↔ c.val ⬝ᵥ w=0 := by
  have dim := M.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,rank,finrank_fin_fun] at dim
  have one : finrank k M.mulVecLin.ker=1 := Nat.add_left_cancel (show 5+finrank k M.mulVecLin.ker=5+1 from dim)
  change (∃ x, M *ᵥ x=w) ↔ _
  rw [←endpointQuadratic_compatibility_iff M sym w]
  constructor
  · intro compatible
    exact (dotProduct_comm ..).trans (compatible c.val c.property)
  · intro van x hx
    obtain ⟨a,eq⟩ := exists_smul_eq_of_finrank_eq_one one nc (⟨x,hx⟩ : M.mulVecLin.ker)
    change w ⬝ᵥ x=0
    rw [←show a • c.val=x from congrArg Subtype.val eq,dotProduct_comm,smul_dotProduct,van,smul_zero]

theorem nineRankFive_productRegular_rows (projection : Claim.projectScalarStrata) :
    ∃ (A : ℝ) (b p₀ : ℕ),0≤A ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],p₀<ringChar k →
      ∀ (F : Poly k 9), F.IsHomogeneous 3 → ∀ (M : Mat k 6),M.IsSymm → M.rank=5 →
      ∀ (B : Fin 6 → Poly k 3), (∀ i,(B i).IsHomogeneous 2) →
      ∀ (a : M.mulVecLin.ker),a≠0 → (∀ t,eval t (quadricRadicalOutputMap M B a)=t 0*t 1) →
      ∀ (C : Poly k 3),C.IsHomogeneous 3 →
      (∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun z ↦ eval z C) x t) →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (fun z : Vec k (9+9) ↦
        quadricRegularCentreScalarPiece F {t : Vec k 3 | t 0≠0} ψ
          (front (n:=3) (front (n:=9) z)) (front (n:=3) (back (m:=9) z))
          (back (m:=6) (front (n:=9) z)) (back (m:=6) (back (m:=9) z))) A b := by
  obtain ⟨K,p,kp,pair⟩ := quadricOddTorus_productLevelSum 6
  obtain ⟨A,b,p',ap,rows⟩ := nineRegular_selectedPhysicalRows projection K kp.le
  refine ⟨A,b,max p p',ap,?_⟩
  intro k _ _ _ _ char F hom M sym rank B bh a na output C ch model ψ nt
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
    have compat (t : Vec k 3) : v+σ • quadricZeroCentreOutputs B t∈M.mulVecLin.range ↔ t 0*t 1=μ := by
      rw [quadricRankFive_image_iff_radical M sym rank a na,dotProduct_add,dotProduct_smul,smul_eq_mul,
        ←quadricRadicalOutput_eval,output]
      change _ ↔ _ = -(a.val ⬝ᵥ v)/σ
      rw [eq_div_iff den]
      constructor <;> intro g <;> linear_combination g
    have est := pair k ((le_max_left ..).trans_lt char) F M sym (rank ▸ by decide) B bh C ch model
      σ den v l (-(ρ*j 0)) ((1-ρ)*j 0) μ compat ψ nt
    rw [rank] at est
    norm_num at est
    rw [show (5:ℝ)=((5:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    change ‖quadricPhysicalPair F ψ h w s‖≤_
    rw [quadricPhysicalPair_centre hom ψ h w s good,norm_mul,AddChar.norm_apply,one_mul]
    exact est
  have bound := rows k ((le_max_right ..).trans_lt char) F hom ψ nt T (fun _ _ ↦ Or.inr rfl) size
  simpa only [T,quadricPhysical_regularAverage] using bound

end DimensionGrowth
