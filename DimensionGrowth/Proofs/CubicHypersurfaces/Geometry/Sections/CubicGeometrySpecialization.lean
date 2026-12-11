/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FibreDimensionSpecialization
public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.UniformBounds.GoodReductionCertificate
public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.VertexDisplacements
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents

/-! Simultaneous good reduction of the dimension of the singular cone
and the number of effective variables in the original coordinates. -/

public noncomputable section
open Module MvPolynomial NumberField
open scoped Classical
namespace DimensionGrowth

theorem singularDimension_reductionTests {R : Type} [CommRing R] {n : ℕ} (F : Poly R n) :
    ∃ H : Finset R, ∀ (k l : Type) [Field k] [IsAlgClosed k] [Field l] [IsAlgClosed l]
      (φ : R →+* k) (ψ : R →+* l), (∀ t ∈ H, φ t = 0 ↔ ψ t = 0) →
      affineDim (singularCone (map φ F)) = affineDim (singularCone (map ψ F)) := by
  let G : Fin (n+1) → Poly R n := Fin.cons F (fun i ↦ pderiv i F)
  obtain ⟨H,dim⟩ := chartAffineDim_reductionTests 1 G
  refine ⟨H,?_⟩
  intro k l _ _ _ _ φ ψ same
  simpa [G, Fin.forall_fin_succ,singularCone,pderiv_map,eval_map] using dim k l φ ψ same

theorem effectiveRank_reductionTests {R : Type} [CommRing R] {n : ℕ} (F : Poly R n) :
    ∃ H : Finset R, ∀ (k l : Type) [Field k] [IsAlgClosed k] [Field l] [IsAlgClosed l]
      (φ : R →+* k) (ψ : R →+* l), (∀ t ∈ H, φ t = 0 ↔ ψ t = 0) →
      effective (map φ F) = effective (map ψ F) := by
  let D := Finset.univ.biUnion fun i : Fin n ↦ (pderiv i F).support
  let eqs (v : Fin n →₀ ℕ) : Poly R n := ∑ i, X i * C ((pderiv i F).coeff v)
  let e := Fintype.equivFin ↥D
  let G (j : Fin (Fintype.card ↥D)) := eqs (e.symm j).val
  obtain ⟨H,dim⟩ := chartAffineDim_reductionTests 1 G
  have chart {k : Type} [Field k] (φ : R →+* k) :
      {x | (∀ j, eval₂ φ x (G j) = 0) ∧ eval₂ φ x (1 : Poly R n) ≠ 0} = vertex (map φ F) := by
    ext x
    let p := ∑ i, x i • pderiv i (map φ F)
    have coeff (v) : p.coeff v = eval₂ φ x (eqs v) := by
      change _ = eval₂Hom φ x _
      simp [p,eqs,pderiv_map,coeff_map,AddMonoidAlgebra.coeff_smul,smul_eq_mul]
    change ((∀ j, eval₂ φ x (G j) = 0) ∧ _) ↔ p = 0
    rw [eval₂_one,and_iff_left (one_ne_zero : (1:k) ≠ 0)]
    constructor
    · intro zero
      ext v
      change p.coeff v = 0
      by_cases hv : v ∈ D
      · simpa only [coeff,G,Equiv.symm_apply_apply] using zero (e ⟨v,hv⟩)
      have out (i : Fin n) : (pderiv i F).coeff v = 0 := notMem_support_iff.mp
        (fun h ↦ hv (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩))
      simp [p,pderiv_map,AddMonoidAlgebra.coeff_smul,coeff_map,out]
    · intro zero j
      change eval₂ φ x (eqs (e.symm j).val) = 0
      rw [← coeff,zero]
      rfl
  refine ⟨H,?_⟩
  intro k l _ _ _ _ φ ψ same
  have dims := dim k l φ ψ same
  rw [chart,chart,(vertex_kernel_rank (map φ F)).1,(vertex_kernel_rank (map ψ F)).1,
    subspace_affineDim,subspace_affineDim] at dims
  have equal : finrank k (Fintype.linearCombination k (fun i ↦ pderiv i (map φ F))).ker =
      finrank l (Fintype.linearCombination l (fun i ↦ pderiv i (map ψ F))).ker := by exact_mod_cast dims
  have left := (vertex_kernel_rank (map φ F)).2
  have right := (vertex_kernel_rank (map ψ F)).2
  omega

/-- For every cubic model over the integers of a fixed number field, a
single nonzero algebraic integer of polynomial norm preserves the two
geometric dimensions at every residue map avoiding it. -/
theorem cubicGeometry_reductionCertificate (K : Type) [Field K] [NumberField K] (n : ℕ) :
    ∃ D : ℕ, ∀ (F : Poly (𝓞 K) n) (T : ℝ), 2 ≤ T → F.totalDegree ≤ 3 →
      (∀ v ∈ F.support, integralWidth (F.coeff v : K) T) →
      let f := map (algebraMap (𝓞 K) K) F
      ∃ z : 𝓞 K, z ≠ 0 ∧ ((Ideal.span {z}).absNorm : ℝ) ≤ T^D ∧
        ∀ (k : Type) [Field k] (ρ : 𝓞 K →+* k), ρ z ≠ 0 →
          effective (map ρ F) = effective f ∧
          affineDim (singularCone (geometric (map ρ F))) = affineDim (singularCone (geometric f)) := by
  let E := AffineTerms n 3
  let e := Fintype.equivFin E
  let p := Fintype.card E
  let P := affineFromCoefficients (fun i : E ↦ (X (e i) : Poly ℤ p))
  obtain ⟨H,rank⟩ := effectiveRank_reductionTests P
  obtain ⟨S,dim⟩ := singularDimension_reductionTests P
  obtain ⟨D,cert⟩ := tests_normProduct K (H ∪ S)
  refine ⟨D,?_⟩
  intro F T big deg width f
  let t (i : Fin p) := F.coeff (e.symm i).val
  let θ := (aeval t : Poly ℤ p →ₐ[ℤ] 𝓞 K).toRingHom
  have model : map θ P = F := by
    rw [show P=_ from rfl,map_affineFromCoefficients]
    simpa [t,θ,Function.comp_def] using affineFromCoefficients_recover F deg
  have narrow (i) : integralWidth (t i : K) T := by
    by_cases h : (e.symm i).val ∈ F.support
    · exact width _ h
    change integralWidth (F.coeff _ : K) T
    rw [notMem_support_iff.mp h]
    exact ⟨isIntegral_zero,fun v ↦ by simp [Module.finrank_pos.ne',(by linarith : 0 ≤ T)]⟩
  obtain ⟨z,nz,sz,keep⟩ := cert T t big narrow
  refine ⟨z,nz,sz,?_⟩
  intro k _ ρ good
  let g := (algebraMap K (Alg K)).comp (algebraMap (𝓞 K) K)
  let r := (algebraMap k (Alg k)).comp ρ
  have inj : Function.Injective g := (algebraMap K (Alg K)).injective.comp RingOfIntegers.coe_injective
  have same (v) (hv : v ∈ H ∪ S) : (r.comp θ) v = 0 ↔ (g.comp θ) v = 0 := by
    change algebraMap k (Alg k) (ρ (θ v)) = 0 ↔ g (θ v) = 0
    rw [map_eq_zero_iff _ (algebraMap k (Alg k)).injective,map_eq_zero_iff _ inj]
    exact keep (RingHom.ker ρ) good v hv
  have original : map (g.comp θ) P = geometric f := by rw [←map_map,model]; exact (map_map ..).symm
  have reduced : map (r.comp θ) P = geometric (map ρ F) := by rw [←map_map,model]; exact (map_map ..).symm
  have rankEq := rank (Alg k) (Alg K) (r.comp θ) (g.comp θ) fun v hv ↦ same _ (Finset.mem_union_left _ hv)
  rw [original,reduced] at rankEq
  refine ⟨(effective_baseChange (E:=Alg k) (map ρ F)).symm.trans
    (rankEq.trans (effective_baseChange (E:=Alg K) f)),?_⟩
  simpa only [original,reduced] using dim (Alg k) (Alg K) (r.comp θ) (g.comp θ)
    (fun v hv ↦ same _ (Finset.mem_union_right _ hv))

end DimensionGrowth
