/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.SurfaceLineReduction
public import DimensionGrowth.Proofs.Fourier.TopDegreeTwists.RankAndFrequencySupport.SmoothTopReduction
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.GoodReductionCertificate
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.BoundaryProjection
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.AffineConeSingletons

/-! A single bounded-norm element for the geometric conditions in the
retained prime pool in the strong coefficient-height cutoff. The line count is over the algebraic closure
of the residue field, including lines which are not rational there. -/

public noncomputable section
open NumberField MvPolynomial Module
open scoped Classical
namespace DimensionGrowth

theorem retainedCubic_certificate (K : Type) [Field K] [NumberField K] :
    ∃ (D : ℝ) (d : ℕ), 0 < D ∧ ∀ T ≥ (2:ℝ), ∀ f : Poly (𝓞 K) 3, f.totalDegree = 3 →
      let g := map (algebraMap (𝓞 K) K) f
      smoothTop g → ¬ruled (geometric (affineCubicClosure g 1 0)) → largeCoefficients g T →
      ∃ c : 𝓞 K, c ≠ 0 ∧ ((Ideal.span {c}).absNorm:ℝ) ≤ T^d ∧
        ∀ (k : Type) [Field k] (red : 𝓞 K →+* k), red c ≠ 0 →
          let h := map red f
          h.totalDegree = 3 ∧ smoothTop h ∧ Irreducible (geometric h) ∧
            CardBound (surfaceLines (geometric (affineCubicClosure h 1 0))) D := by
  let J := AffineTerms 3 3
  let ord := Fintype.equivFin J
  let p := Fintype.card J
  let R := Poly ℤ p
  let F := affineFromCoefficients (fun j : J ↦ (X (ord j) : R))
  obtain ⟨D,hD,lineTests⟩ := surfaceLines_reductionTests
  obtain ⟨L,lines⟩ := lineTests R (integralCubicClosure F)
  obtain ⟨A,top⟩ := singularCone_reductionTests (homogeneousComponent 3 F)
  let H := A ∪ L
  obtain ⟨e,product⟩ := tests_normProduct K H
  obtain ⟨d,affine⟩ := otherPrime_reductionCertificate K 3 3 (by decide)
  refine ⟨D,e+d,hD,?_⟩
  intro T wide f degree g smooth nonruled width
  let t : Vec (𝓞 K) p := fun i ↦ f.coeff (ord.symm i).val
  let θ := (aeval t : R →ₐ[ℤ] 𝓞 K).toRingHom
  have model : map θ F = f := by
    rw [show map θ F = affineFromCoefficients (θ ∘ (fun i : J ↦ X (ord i))) from map_affineFromCoefficients ..]
    simpa [θ,t,Function.comp_def] using affineFromCoefficients_recover f degree.le
  have params (i : Fin p) : integralWidth (t i:K) T := by
    let z := (ord.symm i).val
    by_cases h : z ∈ g.support
    · simpa [g,z,t,coeff_map] using width z h
    · have zero : (t i:K) = 0 := by simpa [g,z,t,coeff_map] using notMem_support_iff.mp h
      rw [zero]; exact ⟨isIntegral_zero,fun v ↦ by simp [finrank_pos.ne',(by linarith : 0 ≤ T)]⟩
  obtain ⟨a,na,ha,retain⟩ := product T t wide params
  have dg : g.totalDegree = 3 := by simpa only [g,totalDegree,support_map_of_injective f RingOfIntegers.coe_injective] using degree
  have geo := affineCubicClosure_geo dg smooth 1 one_ne_zero 0
  obtain ⟨b,nb,hb,affGood⟩ := (affine T f wide degree (cubicAffine_geometric dg (smoothTernaryTop_geo dg smooth)) width).1
  refine ⟨a*b,mul_ne_zero na nb,?_,?_⟩
  · rw [← Ideal.span_singleton_mul_span_singleton,map_mul,Nat.cast_mul,pow_add]
    exact mul_le_mul ha hb (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)
  intro k _ red unit h
  rw [map_mul,mul_ne_zero_iff] at unit
  obtain ⟨dh,irred⟩ := affGood k red unit.2
  change h.totalDegree = 3 at dh
  let gen := (algebraMap K (Alg K)).comp (algebraMap (𝓞 K) K)
  let spec := (algebraMap k (Alg k)).comp red
  let φ := gen.comp θ
  let ψ := spec.comp θ
  have gin : Function.Injective gen := (algebraMap K (Alg K)).injective.comp RingOfIntegers.coe_injective
  have agree (z) (hz : z ∈ H) : φ z = 0 ↔ ψ z = 0 := by
    change gen (θ z) = 0 ↔ algebraMap k (Alg k) (red (θ z)) = 0
    rw [map_eq_zero_iff gen gin,
      map_eq_zero_iff _ (algebraMap k (Alg k)).injective]
    exact (retain (RingHom.ker red) unit.1 z hz).symm
  have generic : map φ F = geometric g := by
    rw [show map φ F = map gen (map θ F) from (map_map ..).symm,model]
    simp only [gen,g,geometric,map_map]
  have special : map ψ F = geometric h := by
    rw [show map ψ F = map spec (map θ F) from (map_map ..).symm,model]
    simp only [spec,h,geometric,map_map]
  have sourceTop : map φ (homogeneousComponent 3 F) = atInfinity g := by
    simp only [boundary_map_homogeneousComponent,generic,atInfinity,dg,geometric]
  have targetTop : map ψ (homogeneousComponent 3 F) = atInfinity h := by
    simp only [boundary_map_homogeneousComponent,special,atInfinity,dh,geometric]
  have source : map φ (integralCubicClosure F) = geometric (affineCubicClosure g 1 0) := by
    rw [integralCubicClosure_map,generic,geometric,← integralCubicClosure_map,integralCubicClosure_field]
    rfl
  have target : map ψ (integralCubicClosure F) = geometric (affineCubicClosure h 1 0) := by
    rw [integralCubicClosure_map,special,geometric,← integralCubicClosure_map,integralCubicClosure_field]
    rfl
  refine ⟨dh,?_,irred,?_⟩
  · change singularCone (atInfinity h) ⊆ {0}
    rw [← targetTop]
    apply top (Alg K) (Alg k) φ ψ (fun z hz ↦ agree z (Finset.mem_union_left L hz))
    rw [sourceTop]
    exact smooth
  · have finite := nonruledSurfaceLines_finite (geo.1.map _) geo.2 nonruled
    have hom := (affineCubicClosure_homogeneous h 1 0).map (algebraMap k (Alg k))
    exact target ▸ lines (Alg K) (Alg k) φ ψ (fun z hz ↦ agree z (Finset.mem_union_right A hz))
      (source ▸ geo.1.map _) (target ▸ hom.totalDegree_le) (source ▸ finite)

end DimensionGrowth
