/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.HyperplaneSectionPolars
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.HyperplaneSixPolarWeights
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.HyperplaneWeightedSection
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.VertexDisplacements
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.GoodSurfaceFrames

/-! Weight bounds in the original frame of an eight-variable cubic
whose maximal singular component spans a hyperplane. -/

public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth

/-- In every weighted effective frame the six variables complementary
to the section vertex cost at most 9/4. The transverse and vertex
directions have weights b and c with 2b+c ≤ 1. -/
theorem hyperplaneSpan_weightBound (hilbert : Claim.quadraticIdealOfSpan)
    {K : Type} [Field K] [CharZero K] {G : Poly K 8} (geo : geoForm 3 G) (full : effective G=8)
    (codim : singularCodim G 3) (hyper : spanCase G 1) {w : Vec ℝ 8} (weights : normalWeights G w) :
    2*(∑ i,w i)-Finset.univ.sup' Finset.univ_nonempty w≤11/2 := by
  classical
  obtain ⟨Z,comp,width⟩ := hyper
  let H := Submodule.span (Alg K) Z
  let F := geometric G
  have hom : F.IsHomogeneous 3 := geo.1.map _
  have rank : effective F=8 := (effective_baseChange G).trans full
  have geometry := hyperplaneSpan_componentGeometry hilbert geo codim comp width
  have stable : ∀ a∈sectionVertexSpace F H, ∀ x∈Z, x+a∈Z := geometry.1
  have vRank : finrank (Alg K) (sectionVertexSpace F H)+7=8 := (geometry.2.2 full.ge).2
  have original : normalWeights F w := by
    refine ⟨weights.1,fun d hd ↦ weights.2 d ?_⟩
    simpa only [F,geometric,support_map_of_injective _ (algebraMap K (Alg K)).injective] using hd
  obtain ⟨σ,z,a,J,outside,inside,nz,sz,sa,inj,disjoint,fill,_,restricted,six⟩ :=
    hyperplane_weightedEffectiveSection F hom w H original width (by omega)
  obtain ⟨T,prime,span,sing⟩ := hyperplaneSection_primeProjection comp.2.1 rfl comp.2.2.1
    stable J inj disjoint fill
  let v (i : Fin 6) := w (σ (pencilSegmentIndex 1 6 (by decide) i))
  have price : (∑ i,v i)≤9/4 :=
    hyperplaneSixPolar_weightSum (homogeneous_linearPullback J hom) six prime span sing restricted
  have active : a∉vertex F := by
    intro van
    let D := Fintype.linearCombination (Alg K) fun i ↦ pderiv i F
    have ranks : effective F+finrank (Alg K) D.ker=8 := (vertex_kernel_rank F).2
    have ker : D.ker=⊥ := Submodule.finrank_eq_zero.mp (by omega)
    exact nz ((Submodule.mem_bot (Alg K)).mp (ker ▸ (show a∈D.ker from van)))
  have origin : (0 : Vec (Alg K) 8)∈Z := by
    obtain ⟨x,hx⟩ := Set.ne_empty_iff_nonempty.mp
      (show Z≠∅ from fun eq ↦ comp.2.1.ne_top (eq ▸ vanishingIdeal_empty))
    simpa using comp.1.2 0 x hx
  have transverse := cubicMixedPolar_weight original sa sz sz
    (hyperplaneSection_transverseMixed hom rfl width comp.2.2.1 origin (stable a inside) active outside)
  have total : ∑ i,w i=w (σ 0)+(∑ i,v i)+w (σ 7) := by
    rw [←Equiv.sum_comp σ w,Fin.sum_univ_succ,Fin.sum_univ_castSucc,←add_assoc]
    congr 2
  have cap := Finset.le_sup' w (Finset.mem_univ (σ 7))
  linarith

end DimensionGrowth
