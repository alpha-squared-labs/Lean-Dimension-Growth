/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarDisplacementStrata
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarFibreComplexity
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarReductionCertificate
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothBlockShiftGrid

/-! Counts on the original small-prime displacement lattice. A single
certificate works for every prime pair, radius, and singular fibre
threshold of the given integral model. -/

public noncomputable section
open MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth

/-- If the generic singular cone has dimension at most e, a geometric
polar fibre of dimension at least e+t at the large prime costs one
displacement condition for t=1 and t+1 conditions for t≥2. -/
theorem polarJump_originalShifts (K : Type) [Field K] [NumberField K] (n : ℕ) (M : ℝ) (hM : 1≤M) :
    ∃ C ≥ (1:ℝ), ∃ A : ℕ, ∃ B₀ : ℝ, ∀ T ≥ (2:ℝ), ∀ F : Poly (𝓞 K) n,
      F.IsHomogeneous 3 → (∀ v,integralWidth (F.coeff v:K) T) →
      let f := geometric (map (algebraMap (𝓞 K) K) F)
      ∃ z : 𝓞 K, z≠0 ∧ ((Ideal.span {z}).absNorm:ℝ)≤T^A ∧
        ∀ B ≥ B₀, ∀ θ ≥ (0:ℝ),
          ∀ (I J : Ideal (𝓞 K)) (_small : I∈primeDyad K (B^(1-θ))) (big : J∈primeDyad K (B^(1+θ))),
            J≠I → z∉J →
            letI : J.IsMaximal := big.2.1.isMaximal big.1
            letI := Ideal.Quotient.field J
            let g := geometric (map (Ideal.Quotient.mk J) F)
            ∀ e t : ℕ, affineDim (singularCone f)≤e → 1≤t → t+1≤n →
              CardBound {h∈shiftPool (K:=K) n I (M*B) | geomGrid
                {x | ↑(e+t)≤affineDim (polarInfinity g x)} ((Ideal.Quotient.mk J) ∘ h)}
                (C*(B^θ)^(n-(if t=1 then 1 else t+1))) := by
  obtain ⟨b,complex⟩ := polarFibreDimension_complexity n
  obtain ⟨C,lo,B₀,grid⟩ := shiftGrid_primeScales K n b M hM
  obtain ⟨A,cert⟩ := polarDisplacement_reductionCertificate K n
  refine ⟨C,lo,A,B₀,?_⟩
  intro T two F hom width f
  obtain ⟨z,nz,size,keep⟩ := cert T two F hom.totalDegree_le width
  refine ⟨z,nz,size,?_⟩
  intro B high θ pos I J sm big distinct good
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro g e t sing jump fit
  let j := if t=1 then 1 else t+1
  have room : j≤n := by dsimp only [j];split <;> omega
  let P (v : WithBot ℕ∞) := ↑(e+t)≤v
  have hf : f.IsHomogeneous 3 := (hom.map _).map _
  have generic : codimAtLeast {h | P (affineDim (polarInfinity f h))} j := by
    by_cases one : t=1
    · subst t
      exact polarInfinity_firstCodim hf sing (by omega)
    · simpa [P,j,one] using polarInfinity_higherCodim (t:=t) hf sing (by omega) fit
  have dim : dimAtMost {h | P (affineDim (polarInfinity f h))} (n-j : ℕ) := by
    rcases generic with empty | ⟨_,cap⟩
    · exact Or.inl empty
    · exact dimAtMost_of_affineDim_le _ cap
  let red := Ideal.Quotient.mk J
  have special := (keep _ red (fun hz ↦ good (Ideal.Quotient.eq_zero_iff_mem.mp hz))).2
    ⟨n-j,by omega⟩ P dim
  have deg : g.totalDegree≤3 := (show g.IsHomogeneous 3 from (hom.map _).map _).totalDegree_le
  exact grid B high θ pos I J sm big distinct _ j (complex _ g deg P)
    (Or.inr ⟨room,affineDim_le_of_dimAtMost special⟩)

end DimensionGrowth
