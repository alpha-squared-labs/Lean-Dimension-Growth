/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarLowJumpCorrelation
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarHighJumpCorrelation
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothBlockReductionCertificate
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothCubicGoodReductions

/-! All nonvertex displacements in the polar estimates in singular codimension at least five
correlation, using one bounded specialization certificate for the jump counts, the opposite ranks
and preservation of the six-coordinate smooth cubic. -/

public noncomputable section
open Module MvPolynomial NumberField
open scoped Classical SchwartzMap
namespace DimensionGrowth

/-- A single certificate, fixed before both primes, suffices for the entire
nonvertex average over the original integral box. Only a characteristic-zero
smooth six-coordinate section is prescribed. -/
theorem polarNonvertex_correlationAverage (gauss : Claim.quadraticAndScalarSums) (slice : Claim.polarSlice)
    (weil : Claim.smoothLeadingFormSum) (budget : Claim.arithmeticDisplacementBudget)
    (K : Type) [Field K] [NumberField K] (s : ℕ) (large : 9≤6+(s+1))
    (b : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) (u : ℝ→ℝ) (w : 𝓢(ℝ,ℂ))
    (hw : ∀ z,w z=(u z:ℂ) ∧ 0≤u z ∧ u z≤1) (A : ℝ) (ao : 1≤A) :
    ∃ C ≥ (0:ℝ), ∃ E p₀ : ℕ, ∃ B₀ : ℝ, ∀ T ≥ (2:ℝ), ∀ F : Poly (𝓞 K) (6+(s+1)),
      F.IsHomogeneous 3 → (∀ i,integralWidth (F.coeff i:K) T) →
      singularCone (geometric (freezeTrailing (0:Vec K (s+1)) (map (algebraMap (𝓞 K) K) F)))⊆{0} →
      ∃ z : 𝓞 K, z≠0 ∧ ((Ideal.span {z}).absNorm:ℝ)≤T^E ∧
        ∀ B ≥ B₀, ∀ (t : ℝ) (_ht : 0<t), t^(finrank ℚ K)=B →
        (∀ j (x : Vec (𝓞 K) j),cutoffProduct b u t x≠0 → ∀ i,integralWidth (x i:K) (A*B)) →
        let L := B^(1/5:ℝ)
        ∀ (I J : Ideal (𝓞 K)) (_sm : I∈primeDyad K (B^(4/5:ℝ))) (big : J∈primeDyad K (B^(6/5:ℝ))), J≠I → z∉J →
        letI : J.IsMaximal := big.2.1.isMaximal big.1
        letI := Ideal.Quotient.field J
        ∀ [Fintype (𝓞 K ⧸ J)], p₀<ringChar (𝓞 K ⧸ J) → Fintype.card (𝓞 K ⧸ J)=ringChar (𝓞 K ⧸ J) →
        ∀ ψ : AddChar (𝓞 K ⧸ J) ℂ, ψ≠1 →
        let red := Ideal.Quotient.mk J
        let G := map red F
        ∀ D : Finset (Vec (𝓞 K) (6+(s+1))), (∀ h∈D,h∈shiftPool (K:=K) (6+(s+1)) I (A*B) ∧ polar G (red ∘ h)≠0) →
        ∀ f : Vec (𝓞 K) (6+(s+1)) →₀ ℝ, (∀ x,f x=cutoffProduct b u t x*centeredReal G (red ∘ x)) →
          (∑ h∈D,|finiteShiftPair f f h|)/L^(6+(s+1))≤C*B^(((6+(s+1):ℕ):ℝ)-16/5) := by
  let e := s+1
  let n := 6+e
  obtain ⟨a,ap,H,p,B₀,low⟩ := polarLowJump_correlationAverage slice weil budget K s b u w hw A ao
  obtain ⟨c,cp,M,B₁,high⟩ := polarHighJump_correlationAverage gauss weil budget K e large b u w hw A ao
  obtain ⟨N,cert⟩ := smoothBlock_reductionCertificate K 6 e
  refine ⟨a+c,add_nonneg ap cp,H+M+N,max p 3,max B₀ B₁,?_⟩
  intro T two F hom coeff smooth
  obtain ⟨x,nx,sx,l⟩ := low T two F hom coeff
  obtain ⟨y,ny,sy,h⟩ := high T two F hom coeff
  obtain ⟨z,nz,sz,keep⟩ := cert T two F hom.totalDegree_le coeff smooth
  have xy : ((Ideal.span {x*y}).absNorm:ℝ)≤T^(H+M) := by
    rw [←Ideal.span_singleton_mul_span_singleton,map_mul,Nat.cast_mul,pow_add]
    exact mul_le_mul sx sy (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)
  refine ⟨x*y*z,mul_ne_zero (mul_ne_zero nx ny) nz,?_,?_⟩
  · rw [←Ideal.span_singleton_mul_span_singleton,map_mul,Nat.cast_mul,pow_add]
    exact mul_le_mul xy sz (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)
  intro B gate t ht vol outer L I J sm big ne away
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro _ char card ψ nt red G D inside f val
  have awayXY : x*y∉J := fun h ↦ away (J.mul_mem_right z h)
  have awayX : x∉J := fun h ↦ awayXY (J.mul_mem_right y h)
  have awayY : y∉J := fun h ↦ awayXY (J.mul_mem_left x h)
  have awayZ : z∉J := fun h ↦ away (J.mul_mem_left (x*y) h)
  have alive : red z≠0 := fun zero ↦ awayZ (Ideal.Quotient.eq_zero_iff_mem.mp zero)
  have clean := (keep (𝓞 K ⧸ J) red alive).2
  have dim := affineDim_le_of_dimAtMost (smoothBlock_singularDimension _ (hom.map _) smooth)
  have redDim := affineDim_le_of_dimAtMost (smoothBlock_singularDimension _ (hom.map _) clean)
  let X (h : Vec (𝓞 K) n) := polarInfinity (geometric G) (algebraMap _ (Alg (𝓞 K ⧸ J)) ∘ (red ∘ h))
  let pass (h : Vec (𝓞 K) n) := affineDim (X h)≤↑(e+2)
  let U := D.filter pass
  let V := D.filter (fun h ↦ ¬pass h)
  let Y (h : Vec (𝓞 K) n) := |finiteShiftPair f f h|
  have lo : (∑ h∈U,Y h)/L^n≤a*B^((n:ℝ)-16/5) :=
    l B ((le_max_left ..).trans gate) t ht vol outer I J sm big ne awayX ((le_max_left ..).trans_lt char) card ψ nt
      dim redDim U (fun h hh ↦ ⟨(inside h (Finset.mem_filter.mp hh).1).1,(inside h (Finset.mem_filter.mp hh).1).2,
        (Finset.mem_filter.mp hh).2⟩) f val
  have hi : (∑ h∈V,Y h)/L^n≤c*B^((n:ℝ)-16/5) :=
    h B ((le_max_right ..).trans gate) t ht vol outer I J sm big ne awayY ψ nt ((le_max_right ..).trans_lt char)
      dim (smoothCubic_nonzero clean) clean V (fun h hh ↦ ⟨(inside h (Finset.mem_filter.mp hh).1).1,
        (inside h (Finset.mem_filter.mp hh).1).2,(polarDimension_dichotomy (X h) (e+2)).resolve_left (Finset.mem_filter.mp hh).2⟩) f val
  have split : (∑ h∈U,Y h)+(∑ h∈V,Y h)=∑ h∈D,Y h := Finset.sum_filter_add_sum_filter_not D pass Y
  change (∑ h∈D,Y h)/L^n≤_
  rw [←split,add_div,add_mul]
  exact add_le_add lo hi

end DimensionGrowth
