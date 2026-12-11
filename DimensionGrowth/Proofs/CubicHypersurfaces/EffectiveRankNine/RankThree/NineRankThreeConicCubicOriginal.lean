/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicCubicCentres
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeConicOriginal
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularPhysicalPairs
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricPhysicalPairBound

/-! The marked conic with a nonzero axial cubic and no axial
quadratic output gives the regular rows in the original coordinates. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem nineRankThree_conicCubic_regularOriginalRows (projection : Claim.projectScalarStrata) :
    ∃ (A : ℝ) (b p₀ : ℕ),0≤A ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],p₀<ringChar k →
      ∀ (F : Poly k 9),F.IsHomogeneous 3 → ∀ (H : Submodule k (Vec k 9)) (L : Vec k 9 ≃ₗ[k] Vec k 9),
      (∀ x,x∈H ↔ back (m:=6) (n:=3) (L x) 0=0) → ∀ (M : Mat k 6),M.IsSymm → M.rank=3 →
      ∀ (B : Fin 6 → Poly k 3),(∀ i,(B i).IsHomogeneous 2) → ∀ (V : QuadricConicFrame M B)
      (c : Poly k 3), c.IsHomogeneous 3 →
      (∀ x t,eval (Fin.append x t) (linearPullback L.symm.toLinearMap F)=quadricZeroCentreModel M B (fun z ↦ eval z c) x t) →
      V.axis 0=0 → (∀ i,eval V.axis (B i)=0) → eval V.axis c≠0 →
      let O := {x : Vec (Alg k) 9 | x∉baseSpace H}
      ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (n:=9) (fun z ↦
        if geomGrid (sectionVertex (geometric F) (baseSpace H)) (front z) then 0 else
        scalarPiece ψ F {x | geomGrid O x} (fun h x s r ↦ s*r*(s+r)≠0 ∧ x+(r/(s+r)) • h∉H) (front z) (back z)) A b := by
  obtain ⟨A,e,p,na,rows⟩ := nineRegular_selectedPhysicalRows projection 8 (by norm_num)
  obtain ⟨b,lift⟩ := nineRegular_hyperplanePullback e
  refine ⟨A,b,max p 3,na,?_⟩
  intro k _ _ _ _ char F hom H L hit M sym rank B bh V c ch model marked zero leading O ψ nt
  let G := linearPullback L.symm.toLinearMap F
  have cub := homogeneous_linearPullback L.symm.toLinearMap hom
  let T (z : Vec k (9+9)) (s : Vec k 2) := quadricPhysicalPair G ψ (front z) (back z) s
  have size (z : Vec k (9+9)) (s : Vec k 2) : ‖T z s‖≤8*residueSize k^(5:ℝ) := by
    change ‖quadricPhysicalPair G ψ (front z) (back z) s‖≤_
    by_cases good : s 0*s 1*(s 0+s 1)≠0
    swap
    · rw [quadricPhysicalPair,ite_eq_right good,norm_zero]
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    let h := front (n:=9) z
    let w := back (m:=9) z
    let σ := s 0+s 1
    let ρ := s 1/σ
    let f := w+(σ*ρ*(1-ρ)) • gradientAt G h
    let v := front (m:=6) (n:=3) f
    let l := back (m:=6) (n:=3) f
    let j := back (m:=6) (n:=3) h
    have est := quadricConic_cubicCentres_bound ((le_max_right ..).trans_lt char) G M sym B bh V c ch model marked zero leading
      σ (right_ne_zero_of_mul good) v l (-(ρ*j 0)) ((1-ρ)*j 0) ψ nt
    change ‖quadricPhysicalPair G ψ h w s‖≤_
    rw [quadricPhysicalPair_centre cub ψ h w s good,norm_mul,AddChar.norm_apply,one_mul]
    rwa [rank,show (((6:ℕ):ℝ)-((3:ℕ):ℝ)/2+1/2)=5 by norm_num] at est
  apply lift k F H L hit ψ nt A na
  simpa only [T,quadricPhysical_regularAverage] using
    rows k ((le_max_left ..).trans_lt char) G cub ψ nt T (fun _ _ ↦ Or.inr rfl) size

end DimensionGrowth
