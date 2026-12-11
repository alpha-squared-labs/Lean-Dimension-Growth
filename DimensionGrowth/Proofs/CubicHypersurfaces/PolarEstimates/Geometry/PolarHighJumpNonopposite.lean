/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarJumpShiftCount
public import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeRankBudgets

/-! The nonopposite contribution of the high-jump polar stratum in the polar estimates in singular
codimension at least five. The displacement count and the six-coordinate completion are both used
at the same large prime and on the original lattice. -/

public noncomputable section
open MvPolynomial NumberField Module
open scoped Classical SchwartzMap
namespace DimensionGrowth

/-- After a single bounded-height specialization test, every subset of
the original high-jump shifts contributes O(B^(n-16/5)) to the normalized
nonopposite sum. Here n=6+s and the polar singular cone has dimension
at least s+3 on the chosen large-prime reduction. -/
theorem polarHighJump_nonoppositeAverage (weil : Claim.smoothLeadingFormSum) (K : Type) [Field K] [NumberField K]
    (s : ℕ) (b : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) (u : ℝ→ℝ) (w : 𝓢(ℝ,ℂ))
    (hw : ∀ z,w z=(u z:ℂ) ∧ 0≤u z ∧ u z≤1) (A : ℝ) (ao : 1≤A) :
    ∃ C ≥ (0:ℝ), ∃ E : ℕ, ∃ B₀ : ℝ, ∀ T ≥ (2:ℝ), ∀ F : Poly (𝓞 K) (6+s),
      F.IsHomogeneous 3 → (∀ i,integralWidth (F.coeff i:K) T) →
      ∃ z : 𝓞 K, z≠0 ∧ ((Ideal.span {z}).absNorm:ℝ)≤T^E ∧
        ∀ B ≥ B₀, ∀ (t : ℝ) (ht : 0<t), t^(finrank ℚ K)=B →
        (∀ j (x : Vec (𝓞 K) j),cutoffProduct b u t x≠0 → ∀ i,integralWidth (x i:K) (A*B)) →
        let L := B^(1/5:ℝ)
        ∀ (I J : Ideal (𝓞 K)) (_sm : I∈primeDyad K (B^(4/5:ℝ))) (big : J∈primeDyad K (B^(6/5:ℝ))), J≠I → z∉J →
        letI : J.IsMaximal := big.2.1.isMaximal big.1
        letI := Ideal.Quotient.field J
        ∀ [Fintype (𝓞 K ⧸ J)] (ψ : AddChar (𝓞 K ⧸ J) ℂ), ψ≠1 → Nat.Coprime 3 (ringChar (𝓞 K ⧸ J)) →
        let red := Ideal.Quotient.mk J
        let G := map red F
        let f₀ := freezeTrailing (0:Vec (𝓞 K ⧸ J) s) G
        affineDim (singularCone (geometric (map (algebraMap (𝓞 K) K) F)))≤s → f₀≠0 →
        singularCone (geometric f₀)⊆{0} → ∀ D : Finset (Vec (𝓞 K) (6+s)),
        (∀ h∈D,h∈shiftPool (K:=K) (6+s) I (A*B) ∧
          geomGrid {v | ↑(s+3)≤affineDim (polarInfinity (geometric G) v)} (red ∘ h)) →
        (∑ h∈D,‖∑' x,shiftProduct b w t ht h x*nonoppositePhysicalKernel ψ G (red ∘ h) (red ∘ x)‖)/L^(6+s)
          ≤C*B^(((6+s:ℕ):ℝ)-16/5) := by
  let n := 6+s
  obtain ⟨H,ho,E,B₁,shifts⟩ := polarJump_originalShifts K n A ao
  obtain ⟨c,cp,physical⟩ := smoothBlockNonopposite weil K 6 s b u w hw A ao
  have hp := zero_le_one.trans ho
  refine ⟨H*c*(2:ℝ)^(4:ℝ),by positivity,E,max 1 B₁,?_⟩
  intro T two F hom coeff
  obtain ⟨z,nz,size,keep⟩ := shifts T two F hom coeff
  refine ⟨z,nz,size,?_⟩
  intro B high t ht vol width L I J sm big ne good
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro _ ψ nt odd red G f₀ dim nf smooth D inside
  have one := (le_max_left ..).trans high
  have bp := zero_lt_one.trans_le one
  have distinctLow : I∈primeDyad K (B^(1-1/5:ℝ)) := by norm_num;exact sm
  have distinctHigh : J∈primeDyad K (B^(1+1/5:ℝ)) := by norm_num;exact big
  have count := keep B ((le_max_right ..).trans high) (1/5) (by norm_num) I J distinctLow distinctHigh ne good
    s 3 dim (by decide) (by dsimp [n];omega)
  have card : (D.card:ℝ)≤H*L^(n-4) := by
    have sub := count.subset (S:=(D:Set _)) (fun h hh ↦ inside h hh)
    simpa only [Set.ncard_coe_finset,show (if (3:ℕ)=1 then 1 else 3+1)=4 by decide] using sub.2
  let q : ℝ := J.absNorm
  have bq : B≤q := ((Real.rpow_one B).ge.trans (Real.rpow_le_rpow_of_exponent_le one (by norm_num : (1:ℝ)≤6/5))).trans big.2.2.1
  have qp : 0<q := bp.trans_le bq
  let Y (h : Vec (𝓞 K) n) := ‖∑' x,shiftProduct b w t ht h x*nonoppositePhysicalKernel ψ G (red ∘ h) (red ∘ x)‖
  have each (h) : Y h≤c*B^s*(q^(4:ℝ)/q) := by
    have row := (physical J big.1 B t ht one bq vol width ψ nt odd G (hom.map _) nf smooth h).2
    convert row using 1
    change c*B^s*(q^(4:ℝ)/q)=c*B^s*q^((6:ℝ)/2)
    rw [←Real.rpow_sub_one qp.ne',show (4:ℝ)-1=6/2 by norm_num]
  have bound := oppositeRank_primeBudget (j:=4) (by dsimp [n];omega : 4≤n) D Y one distinctHigh.2.2.1
    distinctHigh.2.2.2 (by norm_num : (0:ℝ)≤4) hp cp card (fun h _ ↦ each h) (by dsimp [n];push_cast;linarith)
  simpa only [Y,L,show (n:ℝ)-3-1/5=n-16/5 by ring] using bound

end DimensionGrowth
