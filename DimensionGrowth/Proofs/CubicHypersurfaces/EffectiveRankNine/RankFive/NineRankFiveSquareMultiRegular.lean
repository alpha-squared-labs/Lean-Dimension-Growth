/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFive.NineRankFiveSquareMultiLevel
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFive.NineRankFiveSquarePhysicalSupport
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricPhysicalPairBound

/-! The regular-centre table for a descended rank-five flag with a
square radical polar and two or more binary outputs. -/
public noncomputable section
open Module MvPolynomial Matrix
open scoped Classical
namespace DimensionGrowth
open Pencil

theorem nineRankFive_multiSquare_regularRows (projection : Claim.projectScalarStrata) :
    ∃ (A : ℝ) (b p : ℕ),0≤A ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)],p<ringChar k →
    ∀ (F : Poly k 9),F.IsHomogeneous 3 → ∀ (M : Mat k 6),M.IsSymm → M.rank=5 →
    ∀ (B : Fin 6 → Poly k 3),(∀ i,(B i).IsHomogeneous 2) →
    2≤finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))) →
    ∀ (a : M.mulVecLin.ker),a≠0 → ∀ (γ : k),γ≠0 →
    (∀ t : Vec k 3,a.val ⬝ᵥ quadricZeroCentreOutputs B t=γ*(t 0)^2) →
    ∀ (c : Poly k 3),c.IsHomogeneous 3 →
    (∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B (fun u ↦ eval u c) x t) →
    ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (fun z : Vec k (9+9) ↦ quadricRegularCentreScalarPiece F {t : Vec k 3 | t 0≠0} ψ
      (front (n:=3) (front (n:=9) z)) (front (n:=3) (back (m:=9) z))
      (back (m:=6) (front (n:=9) z)) (back (m:=6) (back (m:=9) z))) A b := by
  obtain ⟨A,b,p,nn,project⟩ := nineRankFive_squareSupport_rows projection (23+120+23*120) 6 (by norm_num)
  refine ⟨A,b,max p 4,nn,?_⟩
  intro k _ _ _ _ char F hom M sym rk B bh multi a na γ ng radical c ch model ψ nt
  obtain ⟨W,dim,level⟩ := NineSquarePlane.levelBounds ((le_max_right ..).trans_lt char)
    F M sym rk B bh multi a na γ ng radical c ch model
  obtain ⟨S,cx,cod,grid⟩ := NineSquarePlane.physicalSupport F hom W dim
  let q := residueSize k
  have qp : 0≤q := Nat.cast_nonneg _
  have each (z : Vec k (9+9)) (s : Vec k 2) : ‖quadricPhysicalPair F ψ (front z) (back z) s‖≤6*q^(11/2:ℝ) ∧
      (¬geomGrid (S (extendVec (algebraMap k (Alg k)) z)) s → ‖quadricPhysicalPair F ψ (front z) (back z) s‖≤6*q^(5:ℝ)) := by
    by_cases live : s 0*s 1*(s 0+s 1)≠0
    swap
    · rw [quadricPhysicalPair,ite_eq_right live,norm_zero]
      exact ⟨mul_nonneg (by norm_num) (Real.rpow_nonneg qp _),fun _ ↦ mul_nonneg (by norm_num) (Real.rpow_nonneg qp _)⟩
    let h := front (n:=9) z
    let w := back (m:=9) z
    let σ := s 0+s 1
    let ρ := s 1/σ
    let D := σ*ρ*(1-ρ)
    let g : Vec k (6+3) := w+D • gradientAt F h
    let p := back (m:=6) (n:=3) h
    have ns : σ≠0 := right_ne_zero_of_mul live
    have qq : D=s 0*s 1/(s 0+s 1) := by dsimp [D,ρ,σ];field_simp [show s 0+s 1≠0 from ns];ring
    have pair := level σ ns (front (n:=3) g) (back (m:=6) g) (-(ρ*p 0)) ((1-ρ)*p 0) ψ nt
    rw [quadricPhysicalPair_centre hom ψ h w s live,norm_mul,AddChar.norm_apply,one_mul]
    refine ⟨pair.1.trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg qp _)),fun miss ↦ pair.2 ?_⟩
    rw [show Fin.append (front (m:=6) (n:=3) g) (back (m:=6) (n:=3) g)=g from Fin.append_castAdd_natAdd]
    intro hit
    apply miss (grid _ _ ns ?_)
    simpa only [g,qq,h,w] using hit
  simpa only [quadricPhysical_regularAverage] using project k ((le_max_left ..).trans_lt char) F hom ψ nt S cx cod
    (fun z s ↦ (each z s).1) (fun z s ↦ (each z s).2)

end DimensionGrowth
