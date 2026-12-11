/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.FourVariables.FourPolarSimultaneousPrime
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.PolarFibreComplexity
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.SmoothBlockShiftGrid
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.SingularLoci.SingularCurveSections
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AffineIncidence

/-! The four geometric displacement bounds in the polar pencil estimates in singular codimension
four at the same large prime. The third and fourth sets describe the parts left after removing the
two arithmetic exceptions T and R. -/

@[expose] public noncomputable section
open MvPolynomial NumberField
namespace DimensionGrowth

/-- Outside the arithmetic exceptions the exceptional displacements
of the second row lie on the cubic or on the first polar jump,
those of the third on the second jump, and those of the last on
the singular cone. The whole displacement space is allowed in row one. -/
def fourPolarGeometricSets {k : Type} [Field k] {n : ℕ} (G : Poly k n) (b : ℕ) :
    Fin 4 → Set (Vec k n) :=
  ![Set.univ, {h | eval h G=0} ∪ {h | ↑(b+2)≤affineDim (polarInfinity G h)},
    {h | ↑(b+3)≤affineDim (polarInfinity G h)}, singularCone G]

/-- Complexity is fixed before the field and the equation, including
for the polar jumps, which are defined by geometric fibre dimension. -/
theorem fourPolarGeometricSets_complexity (n : ℕ) : ∃ u, ∀ (k : Type) [Field k] [IsAlgClosed k]
    (G : Poly k n) (b : ℕ), G.totalDegree≤3 → ∀ i, complexity (fourPolarGeometricSets G b i) u := by
  obtain ⟨d,polar⟩ := polarFibreDimension_complexity n
  refine ⟨n+4+d+(n+max (n+1) 3+1),?_⟩
  intro k _ _ G b deg i
  have single (f : Poly k n) (df : f.totalDegree≤3) : complexity {x | eval x f=0} (n+3+1) := by
    let U : Chart k n := ⟨[f],[]⟩
    have bounded : U.bounded 3 := by simp [Chart.bounded,U,df]
    simpa [U,Chart.carrier] using Chart.complexity_carrier bounded
  fin_cases i
  · change complexity Set.univ _
    exact (show complexity (Set.univ : Set (Vec k n)) (n+3+1) by simpa using single 0 (by simp)).enlarge (by omega)
  · exact (complexity_union_add (single G deg) (polar k G deg (fun v ↦ ↑(b+2)≤v))).enlarge (by omega)
  · exact (polar k G deg (fun v ↦ ↑(b+3)≤v)).enlarge (by omega)
  · exact (show complexity (singularCone G) (n+max (n+1) 3+1) from
      singularChart_carrier G ▸ Chart.complexity_carrier (singularChart_bounded_general deg)).enlarge (by omega)

/-- The displacement strata of the original cubic determine all four codimensions after globally
good reduction. The singular dimension is taken in the ambient vector space. -/
theorem fourPolarGeometricSets_codim (cuts : Claim.codimFourShifts)
    {K k : Type} [Field K] [CharZero K] [Field k] [IsAlgClosed k] {n b : ℕ} {F : Poly K n} {G : Poly k n}
    (hn : 10≤n) (ambient : n=b+6) (geo : geoForm 3 F) (cod : singularCodim F 4) (vertexDim : n-effective F<b)
    (nonzero : G≠0) (strata : polarDisplacementSpecializes (geometric F) G)
    (sing : affineDim (singularCone G)=affineDim (singularCone (geometric F))) (i : Fin 4) :
    codimAtLeast (fourPolarGeometricSets G b i) ((![0,1,3,5] : Vec ℕ 4) i) := by
  obtain ⟨_,_,one,three⟩ := cuts K n b F hn ambient geo cod vertexDim
  have transfer (t j : ℕ) (dim : codimAtLeast {h | ↑t≤affineDim (polarInfinity (geometric F) h)} j) :
      dimAtMost {h | ↑t≤affineDim (polarInfinity G h)} (n-j:ℕ) := by
    apply strata.2 ⟨n-j,by omega⟩ (fun v ↦ ↑t≤v)
    rcases dim with empty | ⟨_,cap⟩
    · exact Or.inl empty
    · exact dimAtMost_of_affineDim_le _ cap
  fin_cases i
  · exact Or.inr ⟨Nat.zero_le _,by simp [fourPolarGeometricSets,affineDim_univ]⟩
  · have hyper : dimAtMost {h | eval h G=0} (n-1:ℕ) := by
      obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
      exact hypersurface_dimAtMost nonzero
    exact Or.inr ⟨by change 1≤n; omega,affineDim_le_of_dimAtMost (dimAtMost_union hyper (transfer _ 1 one))⟩
  · exact Or.inr ⟨by change 3≤n; omega,affineDim_le_of_dimAtMost (transfer _ 3 three)⟩
  · obtain ⟨e,actual,rel⟩ := cod
    exact Or.inr ⟨by change 5≤n; omega,by
      change affineDim (singularCone G)≤↑(n-5)
      rw [sing,actual]
      exact_mod_cast (show e≤n-5 by omega)⟩

/-- These codimensions bound original integral displacements in the
small-prime lattice at every compatible large prime. -/
theorem fourPolarGeometricSets_shiftCount (cuts : Claim.codimFourShifts)
    (K : Type) [Field K] [NumberField K] (n b : ℕ) (hn : 10≤n) (ambient : n=b+6) :
    ∃ C ≥ (1:ℝ), ∃ B₀ : ℝ, ∀ B ≥ B₀,
      ∀ (I J : Ideal (𝓞 K)) (_small : I∈primeDyad K (B^(4/5:ℝ)))
        (big : J∈primeDyad K (B^(6/5:ℝ))), J≠I →
        letI : J.IsMaximal := big.2.1.isMaximal big.1
        letI := Ideal.Quotient.field J
        ∀ (F : Poly (𝓞 K) n), let f := map (algebraMap (𝓞 K) K) F
          let G := geometric (map (Ideal.Quotient.mk J) F)
          geoForm 3 f → singularCodim f 4 → n-effective f<b → G≠0 → G.totalDegree≤3 →
          polarDisplacementSpecializes (geometric f) G →
          affineDim (singularCone G)=affineDim (singularCone (geometric f)) →
          ∀ i : Fin 4, CardBound {h∈shiftPool (K:=K) n I B |
            geomGrid (fourPolarGeometricSets G b i) ((Ideal.Quotient.mk J) ∘ h)}
              (C*(B^(1/5:ℝ))^(n-(![0,1,3,5]:Vec ℕ 4) i)) := by
  obtain ⟨u,complex⟩ := fourPolarGeometricSets_complexity n
  obtain ⟨C,positive,B₀,grid⟩ := shiftGrid_primeScales K n u 1 le_rfl
  refine ⟨C,positive,B₀,?_⟩
  intro B high I J small big ne
  let : J.IsMaximal := big.2.1.isMaximal big.1
  let _ := Ideal.Quotient.field J
  intro F f G geo cod vertexDim nonzero deg strata sing i
  have sm : I∈primeDyad K (B^(1-1/5:ℝ)) := by norm_num; exact small
  have lg : J∈primeDyad K (B^(1+1/5:ℝ)) := by norm_num; exact big
  simpa only [one_mul] using grid B high (1/5) (by norm_num) I J sm lg ne _ _
    (complex _ G b deg i) (fourPolarGeometricSets_codim cuts hn ambient geo cod vertexDim nonzero strata sing i)

end DimensionGrowth
