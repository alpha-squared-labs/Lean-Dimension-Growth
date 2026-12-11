/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankFour.NineRankFourScalarLocus
import DimensionGrowth.Proofs.QuadraticForms.MovingRadicals.Estimates.MovingRadicalSingleCurveRows
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricHighRankOriginal

/-! Away from the free scalar family, the zero-level parameter costs one
scalar dimension. Its projected support is the cubic minor in the original
coordinates. Outside that support every scalar has a thin normal fibre. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth.NineRankFour
open Pencil

theorem finite_regular_rows (projection : Claim.projectScalarStrata) :
    ∃ (A : ℝ) (b p : ℕ),0≤A ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)],p<ringChar k →
      ∀ (F : Poly k 9),F.IsHomogeneous 3 → ∀ (M : Mat k 6),M.IsSymm → M.rank=4 →
      ∀ (B : Fin 6 → Poly k 3), (∀ i,(B i).IsHomogeneous 2) → quadricZeroCentreTangentEssential M B →
      ∀ (C : Vec k 3 → k), (∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B C x t) →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → fitsFifth (fun z : Vec k (9+9) ↦
        if free M B (front (n:=3) (back z)) (back (m:=6) (front z)) then 0 else
          quadricRegularCentreScalarPiece F {t : Vec k 3 | t 0≠0} ψ
            (front (n:=3) (front (n:=9) z)) (front (n:=3) (back (m:=9) z))
            (back (m:=6) (front (n:=9) z)) (back (m:=6) (back (m:=9) z))) A b := by
  obtain ⟨A,b,p,nn,rows⟩ := thin_rows projection
  refine ⟨A+16,b+(18+Fintype.card Bool*(18+max 19 22)+Fintype.card Bool),max p 2,by linarith,?_⟩
  intro k _ _ _ char F hom M sym rank B bh ess C model ψ nt
  let v (z : Vec k 18) := front (m:=6) (n:=3) (back (m:=9) (n:=9) z)
  let t (z : Vec k 18) := back (m:=6) (n:=3) (front (m:=9) (n:=9) z)
  let G (z : Vec k 18) := quadricRegularCentreScalarPiece F {x : Vec k 3 | x 0≠0} ψ
    (front (n:=3) (front (n:=9) z)) (v z) (t z) (back (m:=6) (back (m:=9) z))
  let H (z : Vec k 18) := if ¬aligned M B (v z) (t z) ∧ ¬free M B (v z) (t z) then G z else 0
  let J (z : Vec k 18) := if aligned M B (v z) (t z) ∧ ¬free M B (v z) (t z) then G z else 0
  have Hfit : fitsFifth (n:=9) H A b := by
    apply (rows k (by omega) F hom M sym rank B bh ess C model ψ nt).of_norm_le
    intro z
    by_cases yes : ¬aligned M B (v z) (t z) ∧ ¬free M B (v z) (t z)
    swap
    · rw [show H z=0 from ite_eq_right yes,norm_zero];exact norm_nonneg _
    have all (s : Vec k 2) : thin M B (v z) (t z) (s 0) (s 1) := by
      right;by_contra! none;exact yes.1 ⟨_,none⟩
    change ‖H z‖≤‖scalarPlaneAverage (fun s ↦ if thin M B (v z) (t z) (s 0) (s 1) then _ else 0)‖
    rw [show H z=G z from ite_eq_left yes]
    simp only [all,ite_true,quadricPhysical_regularAverage,G,v,t,le_refl]
  obtain ⟨S,cx,cd,on⟩ := scalarLocus M rank B bh ess
  have Jfit := MovingRadical.supportedFifthRows 7 22 1 (by decide) 5 16 (by norm_num) (by norm_num) (by decide) S cx cd J (by
    intro z
    by_cases yes : aligned M B (v z) (t z) ∧ ¬free M B (v z) (t z)
    · rw [show J z=G z from ite_eq_left yes]
      have bd := quadricRegularCentre_twoRadical_ordinary F M sym B bh ess (by omega) C model {x : Vec k 3 | x 0≠0} ψ nt
        (by omega) (front (n:=3) (front (n:=9) z)) (v z) (t z) (back (m:=6) (back (m:=9) z)) yes.2
      rw [rank] at bd
      norm_num at bd ⊢
      exact bd
    · rw [show J z=0 from ite_eq_right yes,norm_zero];exact mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (by
    intro z alive;apply on z;by_contra miss
    change ¬aligned M B (v z) (t z) at miss
    exact alive (by simp [J,miss]))
  apply (fitsFifth_add nn (by norm_num : (0:ℝ)≤16) Hfit Jfit).of_norm_le
  intro z
  change ‖if free M B (v z) (t z) then 0 else G z‖≤‖H z+J z‖
  by_cases f : free M B (v z) (t z) <;> by_cases a : aligned M B (v z) (t z) <;> simp [H,J,f,a]

end DimensionGrowth.NineRankFour
