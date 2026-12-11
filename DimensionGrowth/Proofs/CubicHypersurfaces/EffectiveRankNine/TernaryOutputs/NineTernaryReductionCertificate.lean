/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.TernaryOutputs.NineTernaryBinaryShift
public import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernaryOriginalReduction
import DimensionGrowth.Proofs.QuadraticForms.Pencils.TernaryBlocks.LargeTernaryProjective

/-! The good-prime certificate in `Claim.nineVariableRationalModel`, with all data bounded by the original
integral coefficients. After reduction the linear shift restores binary
quadrics over the actual target field. -/
public noncomputable section
open Module MvPolynomial NumberField
namespace DimensionGrowth.NineRegular

/-- Over every fixed number field a single element of polynomially bounded
norm preserves geometric integrality, all nine essential directions, and
the binary presentation at every residue map avoiding that element. -/
theorem reductionCertificate (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ D : ℕ,∀ (F : Poly (𝓞 K) n) (T : ℝ),2≤T → F.IsHomogeneous 3 →
      (∀ i,integralWidth (F.coeff i:K) T) → let g := map (algebraMap (𝓞 K) K) F
      geoForm 3 g → effective g=9 → ternaryBlock g 6 true →
      ∃ z : 𝓞 K,z≠0 ∧ ((Ideal.span {z}).absNorm:ℝ)≤T^D ∧
        ∀ (k : Type) [Field k] (ρ : 𝓞 K →+* k),ρ z≠0 →
          geoForm 3 (map ρ F) ∧ effective (map ρ F)=9 ∧ ternaryBlock (map ρ F) 6 true := by
  obtain ⟨d,model⟩ := largeTernary_reduction_of_shapeCertificate K 6 n (ternaryBlock_groundReduction K n 6 le_rfl)
  refine ⟨finrank ℚ K+d,?_⟩
  intro F T big hom width g geo eff shape
  obtain ⟨M,B,c,sym,det,bh,ch,rank,_,present⟩ := shape
  have block : ternaryBlock g 6 false := ⟨M,B,c,sym,det,bh,ch,rank,by simp,present⟩
  obtain ⟨a,na,size,good⟩ := model F T big hom width geo ⟨eff,block⟩
  refine ⟨2*a,mul_ne_zero (by norm_num) na,?_,?_⟩
  · have two : ((Ideal.span {(2:𝓞 K)}).absNorm:ℝ)≤T^(finrank ℚ K) := by
      change (((Ideal.span {((2:ℕ):𝓞 K)}).absNorm:ℕ):ℝ)≤_
      rw [Ideal.absNorm_span_natCast,RingOfIntegers.rank,Nat.cast_pow,Nat.cast_ofNat]
      exact pow_le_pow_left₀ (by norm_num) big _
    rw [←Ideal.span_singleton_mul_span_singleton,map_mul,Nat.cast_mul,pow_add]
    gcongr
  intro k _ ρ nonzero
  rw [map_mul,map_ofNat,mul_ne_zero_iff] at nonzero
  let : NeZero (2:k) := ⟨nonzero.1⟩
  obtain ⟨g₀,e,b⟩ := good k ρ nonzero.2
  exact ⟨g₀,e,binaryBlockOfTernary (hom.map ρ) b⟩

end DimensionGrowth.NineRegular
