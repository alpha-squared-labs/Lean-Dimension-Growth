/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarHighJumpNonopposite
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarOppositeScalarRows
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothBlockCorrelations
import all DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.SmoothDiagonal

/-! The actual finite autocorrelation on the high-jump polar stratum in the polar estimates in
singular codimension at least five. Both scalar parts use the same large prime, the same finite
cutoff and the same integral displacement. -/

public noncomputable section
open Module MvPolynomial NumberField
open scoped Classical SchwartzMap
namespace DimensionGrowth

/-- High-jump nonvertex displacements have normalized total autocorrelation
at most a constant times B^(n-16/5). The constant and the exponent of the
integral specialization certificate are uniform in the cubic. -/
theorem polarHighJump_correlationAverage (gauss : Claim.quadraticAndScalarSums)
    (weil : Claim.smoothLeadingFormSum) (budget : Claim.arithmeticDisplacementBudget)
    (K : Type) [Field K] [NumberField K] (s : ℕ) (large : 9≤6+s)
    (b : Basis (Fin (finrank ℚ K)) ℤ (𝓞 K)) (u : ℝ→ℝ) (w : 𝓢(ℝ,ℂ))
    (hw : ∀ z,w z=(u z:ℂ) ∧ 0≤u z ∧ u z≤1) (A : ℝ) (ao : 1≤A) :
    ∃ C ≥ (0:ℝ), ∃ E : ℕ, ∃ B₀ : ℝ, ∀ T ≥ (2:ℝ), ∀ F : Poly (𝓞 K) (6+s),
      F.IsHomogeneous 3 → (∀ i,integralWidth (F.coeff i:K) T) →
      ∃ z : 𝓞 K, z≠0 ∧ ((Ideal.span {z}).absNorm:ℝ)≤T^E ∧
        ∀ B ≥ B₀, ∀ (t : ℝ) (_ht : 0<t), t^(finrank ℚ K)=B →
        (∀ j (x : Vec (𝓞 K) j),cutoffProduct b u t x≠0 → ∀ i,integralWidth (x i:K) (A*B)) →
        let L := B^(1/5:ℝ)
        ∀ (I J : Ideal (𝓞 K)) (_sm : I∈primeDyad K (B^(4/5:ℝ))) (big : J∈primeDyad K (B^(6/5:ℝ))), J≠I → z∉J →
        letI : J.IsMaximal := big.2.1.isMaximal big.1
        letI := Ideal.Quotient.field J
        ∀ [Fintype (𝓞 K ⧸ J)] (ψ : AddChar (𝓞 K ⧸ J) ℂ), ψ≠1 → 3<ringChar (𝓞 K ⧸ J) →
        let red := Ideal.Quotient.mk J
        let G := map red F
        let G₀ := freezeTrailing (0:Vec (𝓞 K ⧸ J) s) G
        affineDim (singularCone (geometric (map (algebraMap (𝓞 K) K) F)))≤s → G₀≠0 →
        singularCone (geometric G₀)⊆{0} → ∀ D : Finset (Vec (𝓞 K) (6+s)),
        (∀ h∈D,h∈shiftPool (K:=K) (6+s) I (A*B) ∧ polar G (red ∘ h)≠0 ∧
          geomGrid {v | ↑(s+3)≤affineDim (polarInfinity (geometric G) v)} (red ∘ h)) →
        ∀ f : Vec (𝓞 K) (6+s) →₀ ℝ, (∀ x,f x=cutoffProduct b u t x*centeredReal G (red ∘ x)) →
          (∑ h∈D,|finiteShiftPair f f h|)/L^(6+s)≤C*B^(((6+s:ℕ):ℝ)-16/5) := by
  let n := 6+s
  obtain ⟨c,cp,E,B₁,nonopp⟩ := polarHighJump_nonoppositeAverage weil K s b u w hw A ao
  obtain ⟨d,dp,H,B₂,opposite⟩ := polarOpposite_originalAverage gauss budget K s large b w A
  refine ⟨c+d,add_nonneg cp dp,E+H,max 1 (max B₁ B₂),?_⟩
  intro T two F hom coeff
  obtain ⟨a,na,sa,nh⟩ := nonopp T two F hom coeff
  obtain ⟨e,ne,se,oh⟩ := opposite T two F hom coeff
  refine ⟨a*e,mul_ne_zero na ne,?_,?_⟩
  · rw [←Ideal.span_singleton_mul_span_singleton,map_mul,Nat.cast_mul,pow_add]
    exact mul_le_mul sa se (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)
  intro B high t ht vol width L I J sm big distinct good
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro _ ψ nt char red G G₀ dim nz smooth D inside f val
  have one : 1≤B := (le_max_left ..).trans high
  have gates := (le_max_right ..).trans high
  have awayA : a∉J := fun h ↦ good (J.mul_mem_right e h)
  have awayE : e∉J := fun h ↦ good (J.mul_mem_left a h)
  let N (h : Vec (𝓞 K) n) := ∑' x,shiftProduct b w t ht h x*nonoppositePhysicalKernel ψ G (red ∘ h) (red ∘ x)
  let O (h : Vec (𝓞 K) n) := ∑' x,shiftProduct b w t ht h x*(oppositePhysicalKernel G (red ∘ h) (red ∘ x):ℂ)
  have bN : (∑ h∈D,‖N h‖)/L^n≤c*B^((n:ℝ)-16/5) :=
    nh B ((le_max_left ..).trans gates) t ht vol width I J sm big distinct awayA ψ nt (coprimeThree_of_largeResidue char)
      dim nz smooth D (fun h hd ↦ ⟨(inside h hd).1,(inside h hd).2.2⟩)
  have bO : (∑ h∈D,‖O h‖)/L^n≤d*B^((n:ℝ)-16/5) :=
    oh B ((le_max_right ..).trans gates) t ht vol I J sm big distinct awayE ψ nt char dim smooth D
      (fun h hd ↦ ⟨(inside h hd).1,(inside h hd).2.1⟩)
  obtain ⟨J₀,box,_⟩ := cutoffGrid (K:=K) n one ao
  have finite : (Function.support (cutoffProduct (m:=n) b u t)).Finite :=
    J₀.finite_toSet.subset (fun x ne ↦ (box x).mpr (width n x ne))
  have each (h : Vec (𝓞 K) n) : |finiteShiftPair f f h|≤‖N h‖+‖O h‖ := by
    have eq := finiteCutoff_centered_physicalSplit b u w (fun z ↦ (hw z).1) t ht finite J G ψ nt f val h
    calc _ = ‖(finiteShiftPair f f h:ℂ)‖ := by simp
         _ = ‖N h+O h‖ := congrArg norm eq
         _ ≤ _ := norm_add_le ..
  have pos : 0≤L^n := pow_nonneg (Real.rpow_nonneg (zero_le_one.trans one) _) _
  calc _ ≤ (∑ h∈D,(‖N h‖+‖O h‖))/L^n :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum (fun h _ ↦ each h)) pos
       _ ≤ _ := by rw [Finset.sum_add_distrib,add_div,add_mul];exact add_le_add bN bO

end DimensionGrowth
