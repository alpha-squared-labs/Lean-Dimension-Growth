/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourierRows
import all DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourier

/-! Complete scalar-piece row tables commute with surjective changes of
the original residue coordinates, including shifts in the kernel. -/
public noncomputable section
open Module
namespace DimensionGrowth

theorem scalarPiece_quotientRows (m n b : ℕ) : ∃ d : ℕ,∀ (k : Type) [Field k] [Fintype k]
    (L : Vec k n →ₗ[k] Vec k m), Function.Surjective L → ∀ (ψ : AddChar k ℂ),ψ≠1 →
    ∀ (G : Poly k m) (S : Set (Vec k m)) (keep : Vec k m → Vec k m → k → k → Prop) (C : ℝ) (T : List (ℝ × ℕ)),
      0≤C → rows (fun z ↦ scalarPiece ψ G S keep (front z) (back z)) T b C →
      rows (fun z ↦ scalarPiece ψ (linearPullback L G) (L ⁻¹' S) (fun h x ↦ keep (L h) (L x))
        (front z) (back z)) (quotientFrequencyTable (n-m) T) d C := by
  obtain ⟨d,_,lift⟩ := quotientFrequency_rows m n b
  refine ⟨d,?_⟩
  intro k _ _ L onto ψ nt G S keep C T cp rows
  obtain ⟨R,right⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have split (x) : L (R x)=x := DFunLike.congr_fun right x
  have count := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at count
  have rk : finrank k L.ker=n-m := by omega
  have hd {s t : ℕ} (x : Vec k s) (y : Vec k t) : front (Fin.append x y)=x := funext (Fin.append_left x y)
  have tl {s t : ℕ} (x : Vec k s) (y : Vec k t) : back (Fin.append x y)=y := funext (Fin.append_right x y)
  apply lift k L (quotientFourierFrequency L) onto C _ _ _ cp rows
  · intro h v
    have ev := scalarPiece_surjectivePullback ψ nt L R split G S keep h (quotientFourierFrequency L v)
    simp only [quotientFourierFrequency_section L R split v,rk] at ev
    simpa only [hd,tl] using ev.1 trivial
  · intro h l off
    have ev := (scalarPiece_surjectivePullback ψ nt L R split G S keep h l).2 (fun e ↦ off ⟨_,e⟩)
    simpa only [hd,tl] using ev

end DimensionGrowth
