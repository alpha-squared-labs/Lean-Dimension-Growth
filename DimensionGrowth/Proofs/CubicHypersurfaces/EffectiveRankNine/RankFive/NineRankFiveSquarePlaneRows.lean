/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFive.NineRankFiveConstantPlane
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricPhysicalPairBound
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricRegularRadicalSystem

/-! In the original rank-five ground frame after the normal shear, a
square binary output gives the fifth-scale regular-centre rows, including
both endpoint deletions and every choice of the two scalars. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth
open Pencil

theorem nineRankFive_squarePlane_regularRows (projection : Claim.projectScalarStrata) :
    ∃ (A : ℝ) (b p₀ : ℕ),0≤A ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],p₀<ringChar k →
      ∀ (F : Poly k 9), F.IsHomogeneous 3 → singularCodim F 3 →
      ∀ (M : Mat k 6), M.IsSymm → M.rank=5 →
      ∀ (B : Fin 6 → Poly k 3) (e f : Vec k 6), (∀ t : Vec k 3,quadricZeroCentreOutputs B t=(t 0)^2 • f+(t 1)^2 • e) →
      ∀ (a : M.mulVecLin.ker),a≠0 → a.val ⬝ᵥ e=0 → a.val ⬝ᵥ f≠0 →
      ∀ (c : Poly k 3),c.IsHomogeneous 3 → (∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun z ↦ eval z c) x t) →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (fun z : Vec k (9+9) ↦ quadricRegularCentreScalarPiece F {t : Vec k 3 | t 0≠0} ψ
        (front (n:=3) (front (n:=9) z)) (front (n:=3) (back (m:=9) z))
        (back (m:=6) (front (n:=9) z)) (back (m:=6) (back (m:=9) z))) A b := by
  obtain ⟨A,b,p,nn,rows⟩ := nineRegular_selectedPhysicalRows projection 6 (by norm_num)
  refine ⟨A,b,max p 3,nn,?_⟩
  intro k _ _ _ _ high F hom cod M sym rank B e f output a na ae af c hc model ψ nt
  have char : 3<ringChar k := (le_max_right ..).trans_lt high
  have size := char.le.trans (Nat.le_of_dvd Fintype.card_pos ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
  have leading := rankFiveSquare_boundaryLeading hom cod size e c hc (fun x z w ↦ by
    rw [model,quadricZeroCentreModel,output]
    change 0*quad M x+((0:k)^2 • f+z^2 • e) ⬝ᵥ x+eval ![0,z,w] c=_
    change _=z^2*(e ⬝ᵥ x)+_
    simp [smul_dotProduct,smul_eq_mul])
  have indep (y z w : k) : quadricZeroCentreOutputs B ![y,z,w]=quadricZeroCentreOutputs B ![y,z,0] := by
    rw [output,output]
    rfl
  let T (z : Vec k (9+9)) (s : Vec k 2) := quadricPhysicalPair F ψ (front z) (back z) s
  have bound (z : Vec k (9+9)) (s : Vec k 2) : ‖T z s‖≤6*residueSize k^(5:ℝ) := by
    by_cases good : s 0*s 1*(s 0+s 1)≠0
    swap
    · change ‖quadricPhysicalPair F ψ (front z) (back z) s‖≤_
      rw [quadricPhysicalPair,ite_eq_right good,norm_zero]
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    let h := front (n:=9) z
    let w := back (m:=9) z
    let σ := s 0+s 1
    let ρ := s 1/σ
    let v := front (m:=6) (n:=3) (w+(σ*ρ*(1-ρ)) • gradientAt F h)
    let l := back (m:=6) (n:=3) (w+(σ*ρ*(1-ρ)) • gradientAt F h)
    let j := back (m:=6) (n:=3) h
    let μ := -(a.val ⬝ᵥ v)/(σ*(a.val ⬝ᵥ f))
    have den : σ≠0 := right_ne_zero_of_mul good
    have compat (t : Vec k 3) (hit : v+σ • quadricZeroCentreOutputs B t∈M.mulVecLin.range) : (t 0)^2=μ := by
      have eq := (quadricRankFive_image_iff_radical M sym rank a na _).mp hit
      rw [output,dotProduct_add,dotProduct_smul,dotProduct_add,dotProduct_smul,dotProduct_smul,ae] at eq
      change _= -(a.val ⬝ᵥ v)/(σ*(a.val ⬝ᵥ f))
      rw [eq_div_iff (mul_ne_zero den af)]
      simp only [smul_eq_mul,mul_zero,add_zero] at eq
      linear_combination eq
    have size := nineRankFive_constantPlaneSum char F M sym rank B c hc leading indep model σ den v l
      (-(ρ*j 0)) ((1-ρ)*j 0) μ compat ψ nt
    change ‖quadricPhysicalPair F ψ h w s‖≤_
    rw [quadricPhysicalPair_centre hom ψ h w s good,norm_mul,AddChar.norm_apply,one_mul,
      show (5:ℝ)=((5:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    exact size
  have table := rows k ((le_max_left ..).trans_lt high) F hom ψ nt T (fun _ _ ↦ Or.inr rfl) bound
  simpa only [T,quadricPhysical_regularAverage] using table

end DimensionGrowth
