/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeSinglePhase
public import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal

/-! Completion at the same large prime used for both off-diagonal
rows. The six free variables cost q^6. Since (6/5)(6+1) ≤ 10,
the completed error is absorbed in B^10/q. -/

public noncomputable section
open Module MvPolynomial NumberField
open scoped SchwartzMap

namespace DimensionGrowth

theorem baseFreeSix_diagonal {K : Type} [Field K] [NumberField K]
    (b : Module.Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) (u : ℝ → ℝ) (w : 𝓢(ℝ,ℂ))
    (hw : ∀ z, w z=(u z:ℂ) ∧ 0≤u z ∧ u z≤1) (M : ℝ) (one : 1≤M) :
    ∃ D : ℝ, 0≤D ∧ ∀ (Q : Ideal (𝓞 K)) [Q.IsMaximal] [Fintype (𝓞 K ⧸ Q)]
      (_nz : Q≠⊥) (B t : ℝ), 0<t → 1≤B → B≤(Q.absNorm:ℝ) → (Q.absNorm:ℝ)≤2*B^(6/5:ℝ) →
      t^(finrank ℚ K)=B →
      letI := Ideal.Quotient.field Q
      ∀ (ψ : AddChar (𝓞 K ⧸ Q) ℂ) (F : Poly (𝓞 K ⧸ Q) 10), ψ≠1 →
        geomNormal F 4 6 (fun M ↦ M.base=∅) →
        let W := cutoffProduct (m:=10) b u t
        (∀ x, W x≠0 → ∀ i, integralWidth (x i:K) (M*B)) →
        ∀ f : Vec (𝓞 K) 10 →₀ ℝ, (∀ x, f x=W x*centeredReal F ((Ideal.Quotient.mk Q) ∘ x)) →
          (∑ x∈f.support,(f x)^2) ≤ D*B^10/(Q.absNorm:ℝ) := by
  obtain ⟨C,cp,moment⟩ := centeredDiagonal_of_transform 10 b u w hw M one ((2:ℝ)^4) (by positivity)
  let A := (2:ℝ)^((6:ℝ)+1)
  have ap : 0≤A := by dsimp [A]; positivity
  refine ⟨C*(1+A),mul_nonneg cp (by positivity),?_⟩
  intro Q _ _ nz B t tp bo lo hi vol
  let _ := Ideal.Quotient.field Q
  intro ψ F nt geo W outer f rep
  let q := (Q.absNorm:ℝ)
  have pos : 0<q := zero_lt_one.trans_le (bo.trans lo)
  have card : Fintype.card (𝓞 K ⧸ Q)=Q.absNorm := by rw [Ideal.absNorm_eq_natCard,Nat.card_eq_fintype_card]
  have transform (l) : ‖singleFT ψ (centered F Set.univ) l‖≤(2:ℝ)^4*q^(6:ℝ) := by
    simpa only [residueSize,card,q,Real.rpow_ofNat] using baseFree_centeredFT geo ψ nt l
  have h := moment Q nz B t tp bo lo vol ψ F _ nt (Real.rpow_nonneg pos.le _) transform outer f.support
  have scale := diagonalTransform_scale (m:=10) (θ:=1/5) (s:=6) bo pos
    (show q≤2*B^(1+1/5:ℝ) by norm_num; exact hi) (by norm_num) (by norm_num)
  simp_rw [rep]
  calc
    _ ≤ C*(B^10/q+q^(6:ℝ)) := h
    _ ≤ C*(B^10/q+A*(B^10/q)) := mul_le_mul_of_nonneg_left (add_le_add le_rfl scale) cp
    _ = C*(1+A)*B^10/(Q.absNorm:ℝ) := by dsimp only [q]; ring

end DimensionGrowth
