/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFourRadicalRows
public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricTwoRadicalRows
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricSixRadicalRows
import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricLargeEffectiveLocal

/-! The scalar sweep and determinant rows joined to the zero centre in the same effective block on
the hyperplane complement of the quadric-span count in effective rank at least ten. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth

def quadricSweepRange (N R : ℕ) : Prop :=
  3≤R ∧ R+5≤N ∨ (6≤R ∧ R+2≤N ∧ N+7≤3*R) ∨ 4≤R ∧ R+4=N

theorem quadricSweep_original_fitsFifth (gauss : Claim.quadraticAndScalarSums) (N : ℕ) (large : 7≤N) :
    ∃ b, ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)], 3<Fintype.card k →
      ∀ (F : Poly k (N+3)), F.IsHomogeneous 3 → effective F=N+3 →
      ∀ (M : Mat k N), M.IsSymm → quadricSweepRange N M.rank →
      ∀ (B : Fin N → Poly k 3), (∀ i,(B i).IsHomogeneous 2) →
      0<finrank k (Submodule.span k (Set.range (quadricZeroCentreRestriction B))) →
      ∀ (C : Vec k 3 → k), (∀ x t, eval (Fin.append x t) F=quadricZeroCentreModel M B C x t) →
      ∀ (ψ : AddChar k ℂ), ψ≠1 → fitsFifth (fun z : Vec k ((N+3)+(N+3)) ↦
        scalarPiece ψ F {y | (back (m:=N) y : Vec k 3) 0≠0} (fun _ _ a r ↦ a*r*(a+r)≠0)
          (front z) (back z)) 48 b := by
  classical
  obtain ⟨a,zero⟩ := quadricZeroCentre_original_rankInput_rows N large
  let n := N+3
  let e := (n+n)+((n+n)+2)+1
  refine ⟨a+e,?_⟩
  intro k _ _ _ size F cub full M sym high B bh pos C model ψ nt
  let H := {t : Vec k 3 | t 0≠0}
  have odd : ringChar k≠2 := fun eq ↦ NeZero.ne (2:k)
    (by simpa using (ringChar.spec k 2).2 (by rw [eq]))
  have first := zero k size F cub full M sym B bh pos (Or.inr gauss) C model ψ nt
  have ess := quadricZeroCentre_tangentEssential_of_effective size F cub full M sym B C model
  have second : fitsFifth (fun z : Vec k (n+n) ↦ quadricRegularCentreScalarPiece F H ψ
      (front (front z)) (front (back z)) (back (front z)) (back (back z))) 16 e := by
    rcases high with ⟨rank,five⟩|⟨rank,two,budget⟩|⟨rank,four⟩
    · by_cases six : M.rank+6≤N
      · have h := quadricRegularCentre_sixRadical_fitsFifth F M sym B bh ess six rank C model H ψ nt odd
        exact (h.enlarge (by dsimp [n,e];omega)).monoConstant (by norm_num)
      · have h := quadricRegularCentre_fiveRadical_fitsFifth F M sym B bh ess five rank (by omega) C model H ψ nt odd
        exact h.enlarge (by dsimp [n,e];omega)
    · exact quadricRegularCentre_twoRadical_fitsFifth F M sym B bh ess two rank budget C model H ψ nt odd
    · exact quadricRegularCentre_fourRadical_fitsFifth F M sym B bh ess four rank C model H ψ nt odd
  simpa only [show (32:ℝ)+16=48 by norm_num] using quadricCentre_originalRows_add (by norm_num : (0:ℝ)≤16) F ψ first second

end DimensionGrowth
