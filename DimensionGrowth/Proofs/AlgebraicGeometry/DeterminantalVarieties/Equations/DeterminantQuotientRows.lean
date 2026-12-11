/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourierRows
public import DimensionGrowth.Proofs.ExponentialSums.DeterminantPhases.DeterminantCosetRankTwoRow

/-! The quarter-scale tables in the original primal and dual coordinates.
All lifts of a displacement in the effective kernel are reserved for
the diagonal estimate. -/

public noncomputable section
open Module MvPolynomial
open scoped Classical
namespace DimensionGrowth

theorem centeredCorrelation_quotientRows (m n b : ℕ) :
    ∃ b', ∀ (k : Type) [Field k] [Fintype k] (L : Vec k n →ₗ[k] Vec k m), Function.Surjective L →
      ∀ (G : Poly k m) (ψ : AddChar k ℂ), ψ≠1 → ∀ (C : ℝ) (table : List (ℝ × ℕ)), 0≤C →
      rows (fun z : Vec k (m+m) ↦ if front z=0 then 0 else correlationFT ψ (centered G Set.univ) (front z) (back z))
        table b C →
      rows (fun z : Vec k (n+n) ↦ if L (front z)=0 then 0 else
        correlationFT ψ (centered (linearPullback L G) Set.univ) (front z) (back z))
        (quotientFrequencyTable (n-m) table) b' C := by
  obtain ⟨b',_,lift⟩ := quotientFrequency_rows m n b
  refine ⟨b',?_⟩
  intro k _ _ L onto G ψ nt C table pos rows
  obtain ⟨R,inv⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have split (y) : L (R y)=y := DFunLike.congr_fun inv y
  have total := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at total
  have rk : finrank k L.ker=n-m := by omega
  have hd {s t : ℕ} (x : Vec k s) (y : Vec k t) : front (Fin.append x y)=x := funext (Fin.append_left x y)
  have tl {s t : ℕ} (x : Vec k s) (y : Vec k t) : back (Fin.append x y)=y := funext (Fin.append_right x y)
  have pull : centered (linearPullback L G) Set.univ = (centered G Set.univ) ∘ L := by
    funext x; simp only [centered,Set.mem_univ,ite_true,Function.comp_apply,eval_linearPullback]
  apply lift k L (quotientFourierFrequency L) onto C _ _ table pos rows
  · intro h v
    simp only [hd,tl,pull]
    by_cases zero : L h=0
    · simp [zero]
    simp only [zero,ite_false]
    have eq := correlationFT_surjectivePullback ψ nt L R split (centered G Set.univ) h (quotientFourierFrequency L v)
    simp only [quotientFourierFrequency_section L R split v,rk] at eq
    exact eq.1 trivial
  · intro h l off
    simp only [hd,tl,pull]
    by_cases zero : L h=0
    · simp [zero]
    simp only [zero,ite_false]
    exact (correlationFT_surjectivePullback ψ nt L R split (centered G Set.univ) h l).2
      (fun eq ↦ off ⟨_,eq⟩)

theorem quotientFrequency_quarterExponent {m n : ℕ} (hm : m≤n) (table : List (ℝ × ℕ))
    (exps : ∀ a∈table,5*a.1-a.2≤4*(m:ℝ)-13) :
    ∀ a∈quotientFrequencyTable (n-m) table,(1+(1:ℝ)/4)*a.1-(1/4)*a.2≤(n:ℝ)-3-1/4 := by
  intro a h
  rcases List.mem_cons.mp h with rfl | mem
  · norm_num; linarith [Nat.cast_nonneg (α:=ℝ) n]
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
  simp only [Nat.cast_add,Nat.cast_sub hm]
  linarith [exps e he]

@[expose] def determinantSectionTable : List (ℝ × ℕ) := [(3,0),(4,1),(4,2),(5,6),(6,12)]

@[expose] def determinantMatrixTable : List (ℝ × ℕ) := [(3,0),(4,1),(5,3),(6,7),(7,13)]

theorem determinant_quarterExponents :
    (∀ a∈determinantSectionTable,5*a.1-a.2≤4*(8:ℝ)-13) ∧
    (∀ a∈determinantMatrixTable,5*a.1-a.2≤4*(9:ℝ)-13) := by
  constructor <;> intro a mem <;>
    simp only [determinantSectionTable,determinantMatrixTable,List.mem_cons,List.not_mem_nil,or_false] at mem <;>
    rcases mem with rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- Hyperplane rows of `Claim.determinantAndSections` with an arbitrary vector vertex, pulled
back to the original residue coordinates at the prescribed prime. -/
theorem determinantSection_originalRows (cosets : Claim.determinantCosets) (n : ℕ) :
    ∃ C ≥ (0:ℝ), ∃ b p₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k], p₀<ringChar k →
      ∀ (L : Vec k n →ₗ[k] Vec k 8), Function.Surjective L → ∀ (G : Poly k 8) (ψ : AddChar k ℂ),
        G.IsHomogeneous 3 → ψ≠1 → (determinantSection (geometric G) 2 ∨ determinantSection (geometric G) 3) →
        rows (fun z : Vec k (n+n) ↦ if L (front z)=0 then 0 else
          correlationFT ψ (centered (linearPullback L G) Set.univ) (front z) (back z))
          (quotientFrequencyTable (n-8) determinantSectionTable) b C := by
  obtain ⟨C,b,p,estimate⟩ := cosets
  obtain ⟨b',lift⟩ := centeredCorrelation_quotientRows 8 n b
  refine ⟨max 0 C,le_max_left ..,b',p,?_⟩
  intro k _ _ high L onto G ψ hom nt model
  obtain ⟨S,classes,cover⟩ := estimate k high G ψ hom nt model
  apply lift k L onto G ψ nt _ _ (le_max_left ..)
  refine ⟨S,classes,?_⟩
  intro x
  obtain ⟨a,mem,inside,size⟩ := cover x
  exact ⟨a,mem,inside,size.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg (Nat.cast_nonneg _) _))⟩

end DimensionGrowth
