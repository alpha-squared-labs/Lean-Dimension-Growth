/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RankThree.NineRankThreeBaseFreeLevels
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.RegularPencils.NineRegularProjectedRowSum

/-! The unrestricted row for regular centres on a base-point-free net of
ternary radical quadrics. Both original normal endpoints may be deleted. -/
public noncomputable section
open Matrix Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem nineRankThree_baseFree_regularRows {k : Type} [Field k] [Fintype k] [NeZero (2:k)] (odd : ringChar k≠2)
    (F : Poly k 9) (M : Mat k 6) (sym : M.IsSymm) (rank : M.rank=3) (B : Fin 6 → Poly k 3)
    (bh : ∀ i,(B i).IsHomogeneous 2)
    (free : ∀ t : Vec (Alg k) 3,(∀ a : M.mulVecLin.ker,eval t (geometric (quadricRadicalOutputMap M B a))=0) → t=0)
    (C : Vec k 3 → k) (model : ∀ x t,eval (Fin.append x t) F=quadricZeroCentreModel M B C x t)
    (O : Set (Vec k 3)) (ψ : AddChar k ℂ) (nt : ψ≠1) : fitsFifth (fun z : Vec k (9+9) ↦
      quadricRegularCentreScalarPiece F O ψ (front (n:=3) (front (n:=9) z)) (front (n:=3) (back (m:=9) z))
        (back (m:=6) (front (n:=9) z)) (back (m:=6) (back (m:=9) z))) 8 56 := by
  apply fitsFifth_of_finiteSupports (b:=19) (fun _ : Unit ↦ ((9/2:ℝ),0)) (fun _ ↦ Set.univ)
  · intro i;norm_num
  · intro i;decide
  · intro i;exact NineRegular.wholeSize
  · intro i;exact Or.inr ⟨by decide,by simp [affineDim_univ]⟩
  intro z
  refine ⟨(),Set.mem_univ _,?_⟩
  have bound := quadricRegularCentre_bound_of_fibreCard F M sym B C model O ψ nt odd
    (front (n:=3) (front (n:=9) z)) (front (n:=3) (back (m:=9) z))
    (back (m:=6) (front (n:=9) z)) (back (m:=6) (back (m:=9) z)) 8 (by norm_num)
    (fun b r den ↦ by exact_mod_cast quadricRadical_baseFreeCompatible_card M sym B bh free _ _ _ b r den)
  rw [rank] at bound
  convert bound using 2
  norm_num

end DimensionGrowth
