/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFourNormalCorankOneCentre
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFourNormalOriginalCentre
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFourNormalBinaryPair

/-! The regular fixed scalar pair in ten variables for every rational
section-vertex tangent rank, including its odd corank-one remainder. -/
public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.QuadricFourNormal

theorem ten_pair (weil : Claim.smoothLeadingFormSum) :
    ∃ (K : ℝ) (p₀ : ℕ),0≤K ∧ ∀ (k : Type) [Field k] [Fintype k] [NeZero (2:k)] [NeZero (3:k)]
      [NeZero (2:Alg k)] [NeZero (3:Alg k)],p₀<ringChar k → ∀ (F : Poly k 10),F.IsHomogeneous 3 →
      ∀ (H : Submodule k (Vec k 10)),finrank k (sectionVertexSpace F H)+3=finrank k H →
      ∀ (L : Vec k 10 ≃ₗ[k] Vec k 6 × Vec k 4), (∀ x,x∈H ↔ (L x).2 0=0) →
      ∀ (M : Mat k 6),M.IsSymm → ∀ (B : Vec k 4 →ₗ[k] Vec k 6),Function.Surjective (M.mulVecLin.range.mkQ.comp B) →
      ∀ (C : Poly k 4), (∀ x t,eval (L.symm (x,t)) F=t 0*quad M x+t 0*dot x (B t)+eval t C) →
      ∀ (ψ : AddChar k ℂ),ψ≠1 → ∀ (h w : Vec k 10) (b r : k),b+r≠0 →
      ‖phaseSum ψ {x | appendMask {y | (L y).2 0≠0} h x ∧ coeff (L h).2 (L x).2 b r≠0}
        (fun x ↦ b*eval x F+r*eval (x+h) F+dot w x)‖≤K*residueSize k^(6:ℝ) := by
  obtain ⟨A,p,pos,oddCentre⟩ := corank_one_centre 6
  refine ⟨max A 4,max p 6,pos.le.trans (le_max_left ..),?_⟩
  intro k _ _ _ _ _ _ char F hom H rel L hyper M sym B onto C model ψ nt h w b r den
  have char6 : 6<ringChar k := by omega
  have size6 := char6.trans_le (Nat.le_of_dvd Fintype.card_pos ((ringChar.spec k _).mp (Nat.cast_card_eq_zero k)))
  have cap : M.rank≤6 := (rank_le_card_width M).trans_eq (by simp)
  have nonneg : 0≤residueSize k^(6:ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  by_cases full : M.rank=6
  · obtain ⟨J,D,dh,same,sep⟩ := tangent_shear hom L M sym full B C model
    have hyperJ (x) : x∈H ↔ (J x).2 0=0 := by rw [same,hyper]
    have eq0 (x : Vec k 6) : dot x 0=0 := dotProduct_zero _
    obtain ⟨_,sq,_⟩ := groundVertexFrame_ternaryBoundary hom (by omega) H rel J M 0 D dh hyperJ
      (fun x t ↦ by simpa only [LinearMap.zero_apply,eq0,mul_zero,add_zero] using sep x t)
    have pair := separated_pair weil (by omega) size6 F J M sym full D dh sq sep ψ nt h w b r den
    rw [show ((6:ℕ):ℝ)/2+3=6 by norm_num] at pair
    simp only [same] at pair
    exact pair.trans (mul_le_mul_of_nonneg_right (le_max_right ..) nonneg)
  by_cases rank : M.rank=5
  · obtain ⟨J,D,u,g,ℓ,dh,ker,gu,sur,same,sep⟩ := corank_one_shear hom L M sym (by omega) B onto C model
    have hyperJ (x) : x∈H ↔ (J x).2 0=0 := by rw [same,hyper]
    obtain ⟨_,sq,_⟩ := groundVertexFrame_ternaryBoundary hom (by omega) H rel J M (ℓ.smulRight u) D dh hyperJ sep
    have nℓ : ℓ≠0 := by
      obtain ⟨t,ht⟩ := sur 1
      exact fun z ↦ zero_ne_one (by simpa only [z,LinearMap.zero_apply] using ht)
    let σ := b+r
    let ρ := r/σ
    let f := w+(σ*ρ*(1-ρ)) • gradientAt F h
    let s := (J h).2 0
    have centre := original_centre F hom J ψ h w b r den
    have pair := oddCentre k ((le_max_left ..).trans_lt char) 10 F J M sym (rank ▸ (by decide : Odd 5))
      D dh sq u g ℓ ker gu nℓ sep σ den (-(ρ*s)) ((1-ρ)*s) (normalCovector J f) (tangentCovector J f) ψ nt
    have cost : ((6:ℕ):ℝ)-M.rank/2+5/2=6 := by rw [rank];norm_num
    rw [cost] at pair
    have combined := centre.le.trans pair
    simp only [same] at combined
    exact combined.trans (mul_le_mul_of_nonneg_right (le_max_left ..) nonneg)
  have low : M.rank≤4 := by omega
  have exp : (4:ℝ)+M.rank/2≤6 := by
    have lim : (M.rank:ℝ)≤4 := by exact_mod_cast low
    linarith
  have pair := original_pair F L M sym B onto C model {t | t 0≠0} ψ nt (by omega) h w b r den
  have qone : 1≤residueSize k := by change (1:ℝ)≤(Fintype.card k:ℝ);exact_mod_cast Fintype.card_pos (α:=k)
  exact pair.trans (mul_le_mul ((by norm_num : (2:ℝ)≤4).trans (le_max_right ..))
    (Real.rpow_le_rpow_of_exponent_le qone exp) (Real.rpow_nonneg (Nat.cast_nonneg _) _) (pos.le.trans (le_max_left ..)))

end DimensionGrowth.QuadricFourNormal
