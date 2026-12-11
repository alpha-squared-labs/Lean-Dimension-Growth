/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneBase.PlaneInBaseMarkedEndpoint
import DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.QuotientFourier
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineSingleEndpoint
import all DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal

/-! The single-transform estimate on the actual rank-eight open in the
full original residue grid of `Claim.planeInBase`. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- Both the support in the original frequency coordinates and the q^(n-4)
bound are uniform in the cubic and the number of vertex directions. -/
@[expose] def PlaneBaseOriginalSingle : Prop :=
    ∃ (p₀ : ℕ) (C : ℝ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k],p₀<ringChar k →
      ∀ (n : ℕ) (F : Poly k n) (D : PlaneBaseEndpointData F) (ψ : AddChar k ℂ) (l : Vec k n),ψ≠1 →
      let T := singleFT ψ (centered F {x | (hessian F x).rank=8}) l
      (¬(∀ v∈D.quotient.ker,dot l v=0) → T=0) ∧ ‖T‖≤C*residueSize k^(n-4)

theorem planeBase_originalSingle (base : EtaleData) (ι : EllipticArtinSchreier.Coeff →+* ℂ)
    (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι)) : PlaneBaseOriginalSingle := by
  classical
  obtain ⟨p,C,cp,estimate⟩ := planeBase_singleTransform base ι orth 14
  refine ⟨p,C,cp,?_⟩
  intro k _ _ good n F D ψ l nt T
  let L := D.quotient
  obtain ⟨J,right⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr D.onto)
  have split (z) : L (J z)=z := DFunLike.congr_fun right z
  let O := {z : Vec k 8 | geomGrid D.endpoint.openSet z}
  have pull : centered F {x | (hessian F x).rank=8}=centered D.endpoint.F O ∘ L := by
    funext z
    have same : z∈{x | (hessian F x).rank=8} ↔ L z∈O := (D.originalOpen z).symm
    simp only [centered,same,Function.comp_apply]
    rw [(congrArg (eval z) D.equation).trans (eval_linearPullback L z D.endpoint.F)]
  have ft := singleFT_surjectivePullback ψ nt L J split (centered D.endpoint.F O) l
  have ann := quotientFourierFrequency_iff L J split l
  have zero (miss : ¬(∀ v∈L.ker,dot l v=0)) : T=0 := by
    dsimp only [T];rw [pull];exact ft.2 (fun hit ↦ miss (ann.mp hit))
  refine ⟨zero,?_⟩
  by_cases hit : ∀ v∈L.ker,dot l v=0
  · dsimp only [T]
    rw [pull,ft.1 (ann.mpr hit),norm_mul,norm_pow,Complex.norm_natCast]
    have bound := estimate k good D.endpoint D.factor D.outputFrame D.outputs
      D.normalOpen D.complexity_open ψ (quotientFourierFrequency J l) nt
    rw [singleEndpoint_original_eq_centeredFT D.endpoint ψ nt] at bound
    have dim := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr D.onto,finrank_top,Module.finrank_fin_fun,Module.finrank_fin_fun] at dim
    change residueSize k^(finrank k L.ker)*_≤_
    calc _ ≤ residueSize k^(finrank k L.ker)*(C*residueSize k^4) :=
            mul_le_mul_of_nonneg_left bound (pow_nonneg (Nat.cast_nonneg _) _)
         _ = C*residueSize k^(n-4) := by rw [show n-4=finrank k L.ker+4 by omega,pow_add];ring
  · rw [zero hit,norm_zero]
    exact mul_nonneg cp.le (pow_nonneg (Nat.cast_nonneg _) _)

end DimensionGrowth
