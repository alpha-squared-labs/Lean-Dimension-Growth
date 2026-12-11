/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.Dwork.BettiDworkFredholmEntire
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic

/-! Every coefficient of the Fredholm determinant is the actual limit of
the corresponding coefficient of det(1 - T A) for its finite sections. -/
@[expose] public noncomputable section
open Finset Filter Matrix MvPowerSeries
open scoped Topology Classical
namespace DimensionGrowth.BettiPhaseGraph
variable {J K : Type} [Fintype J] [NormedField K] [CompleteSpace K] [IsUltrametricDist K]

def dworkFiniteMatrix (q : ℕ) (G : MvPowerSeries J K) (T : Finset (J →₀ ℕ)) : Matrix T T K :=
  Matrix.of (fun i j ↦ dworkMatrixEntry q G i.val j.val)

omit [Fintype J] [CompleteSpace K] [IsUltrametricDist K] in
theorem dworkFiniteMatrix_coeff (q : ℕ) (G : MvPowerSeries J K) (T : Finset (J →₀ ℕ)) (n : ℕ) :
    (dworkFiniteMatrix q G T).charpolyRev.coeff n=∑ s∈T.powersetCard n,dworkSignedMinor q G s := by
  classical
  let M := dworkFiniteMatrix q G T
  let i : T ↪ (J →₀ ℕ) := Function.Embedding.subtype _
  have full : univ.map i=T := by ext x; simp [i]
  have mapSets : T.powersetCard n=(univ.powersetCard n).map (mapEmbedding i).toEmbedding :=
    (congrArg (powersetCard n) full).symm.trans (powersetCard_map i n univ)
  have rev : M.charpolyRev=det (1+(Polynomial.X : Polynomial K) • (-M).map Polynomial.C) := by
    rw [Matrix.charpolyRev,Matrix.map_neg Polynomial.C (map_neg _) M,smul_neg,sub_eq_add_neg]
  change M.charpolyRev.coeff n=_
  rw [rev,Matrix.coeff_det_one_add_X_smul_eq_sum_minors,mapSets,sum_map]
  apply sum_congr rfl
  intro s _
  let e := s.equivMap i
  simp only [Matrix.submatrix_neg,Pi.neg_apply,Matrix.det_neg,Fintype.card_coe]
  change (-1:K)^s.card*_ = dworkSignedMinor q G (s.map i)
  rw [dworkSignedMinor,card_map]
  congr 1
  let A : Matrix (s.map i) (s.map i) K := dworkFiniteMatrix q G (s.map i)
  exact Matrix.det_submatrix_equiv_self e A

theorem dworkFredholmCoeff_finiteDet {q : ℕ} (hq : 1<q) {G : MvPowerSeries J K} {ρ : ℝ}
    (pos : 0<ρ) (small : ρ<1) (bound : DworkCoefficientBound ρ G) (n : ℕ) :
    Tendsto (fun T ↦ (dworkFiniteMatrix q G T).charpolyRev.coeff n)
      atTop (𝓝 (dworkFredholmCoeff q G n)) := by
  simp_rw [dworkFiniteMatrix_coeff]
  exact dworkFredholmCoeff_sections hq pos small bound n

end DimensionGrowth.BettiPhaseGraph
