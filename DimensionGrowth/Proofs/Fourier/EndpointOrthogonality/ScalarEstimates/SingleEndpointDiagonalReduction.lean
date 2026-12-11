/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointHighOutputDiagonal
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPeriodSupport

/-! In the four-normal diagonal statement the only remaining estimate is
numerical. It concerns at most four independent output values and a cubic
which does not vanish on the Galois hull of the geometric free plane. -/
@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

def fourNormalSingleLowOutputAmplitude : Prop :=
  ∀ f b : ℕ, ∃ (C : ℝ) (p₀ : ℕ), ∀ (k : Type) [Field k] [Fintype k], p₀<ringChar k →
    ∀ (E : Endpoint k (f+4) f 4) (ψ : AddChar k ℂ), ψ≠1 → complexity E.openSet b →
    (∀ v,dimAtMost (singleEndpointIncidence E v) 2) → endpointOutputValueRank E≤4 →
    (∃ w∈endpointGaloisHull E,eval w (geometric E.F)≠0) →
    ∀ l,‖E.original ψ 0 l false‖≤C*residueSize k^(f+1)

theorem fourNormalSingle_iff_lowOutputAmplitude : Claim.fourNormalSingle ↔ fourNormalSingleLowOutputAmplitude := by
  constructor
  · intro full f b
    obtain ⟨C,p,B,bound⟩ := full f b
    refine ⟨C,p,fun k _ _ good E ψ nt mask fibre _ _ ↦ ?_⟩
    obtain ⟨_,_,_,all⟩ := bound k good E ψ nt mask fibre
    exact fun l ↦ (all l).1
  · intro low f b
    obtain ⟨C,p,amplitude⟩ := low f b
    obtain ⟨D,B,zero⟩ := fourNormalSingle_of_zeroGaloisHull f b
    let n := f+4
    refine ⟨max C D,max p 2,max B (n+(n+1)+1),?_⟩
    intro k _ _ good E ψ nt mask fibre
    have odd : ringChar k≠2 := by omega
    have pow : 0≤residueSize k^(f+1) := by unfold residueSize;positivity
    by_cases vanish : ∀ w∈endpointGaloisHull E,eval w (geometric E.F)=0
    · obtain ⟨S,hS,dim,bounds⟩ := zero k E ψ nt odd mask fibre vanish
      exact ⟨S,hS.enlarge (le_max_left ..),dim,fun l ↦ ⟨(bounds l).1.trans
        (mul_le_mul_of_nonneg_right (le_max_right ..) pow),(bounds l).2⟩⟩
    · have rank : endpointOutputValueRank E≤4 := by
        by_contra! large
        apply vanish
        apply endpointGaloisHull_zero_of_fiveOutputValues E _ large
        simpa only [map_ofNat] using (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero odd)
      obtain ⟨S,hS,dim,off⟩ := singleEndpoint_periodSupport E ψ nt (f-4) (by omega)
      push Not at vanish
      have all := amplitude k (lt_of_le_of_lt (le_max_left ..) good) E ψ nt mask fibre rank vanish
      exact ⟨S,hS.enlarge (le_max_right ..),dim,fun l ↦ ⟨(all l).trans
        (mul_le_mul_of_nonneg_right (le_max_left ..) pow),off l⟩⟩

end DimensionGrowth
