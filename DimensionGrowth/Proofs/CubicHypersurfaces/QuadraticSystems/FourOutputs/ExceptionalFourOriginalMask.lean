/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FourOutputs.ExceptionalFourEndpointMask
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.DeletedEndpointBox
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputFlagDescent
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointGeometry

/-! Pulling the `Claim.exceptionalFourOutputModel` hyperplane and its grid cost back across the rational
quotient preserves the original coordinates, including the vertex. -/
public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.ExceptionalFour

/-- A residue-field model with any vertex supplies an admissible singleton
hyperplane mask on the original grid. The projection of both endpoints uses
the same rational quotient. -/
theorem residueOriginalMask {k : Type} [Field k] [Fintype k] {n : ℕ} (F : Poly k n)
    (char : 3<ringChar k) (geo : geoForm 3 F) (model : exceptionalFour (geometric F)) :
    ∃ (L : Vec k n →ₗ[k] Vec k 8) (A : Endpoint k 8 4 4) (D : Submodule k (Vec k n)),
      Function.Surjective L ∧ F=linearPullback L A.F ∧ A.H=forms (Alg k) ∧
      A.normalOpen={u | u 1≠0} ∧ finrank k D+1=n ∧
      let P := (L.toMatrix'.map (algebraMap k (Alg k))).mulVecLin
      P ⁻¹' A.openSet=(baseSpace D : Set (Vec (Alg k) n))ᶜ ∧
      admissibleOpen (baseSpace D) (P ⁻¹' A.openSet) (n+14) := by
  classical
  obtain ⟨_,G,L,sur,pull,shape,pres⟩ := residueQuotient char geo model
  letI : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero (by omega : ringChar k≠2))⟩
  obtain ⟨H,A,rk,rep,outs,away,normalOpen,_,bound⟩ := groundEndpoint G shape.1 pres
  let P := (L.toMatrix'.map (algebraMap k (Alg k))).mulVecLin
  let D := H.comap L
  have rank := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at rank
  have dim : finrank k D+1=n := by have := quotientComap_finrank L sur H; change finrank k (H.comap L)+1=n; omega
  have plane : P ⁻¹' A.openSet=(baseSpace D : Set (Vec (Alg k) n))ᶜ := by
    rw [away,show baseSpace D=(baseSpace H).comap P from baseSpace_quotientComap L sur H]
    rfl
  refine ⟨L,A,D,sur,rep ▸ pull,outs,normalOpen,dim,plane,complexity_linearPullback P bound,[baseSpace D],by simp,
    by simp,?_,?_,?_⟩
  · intro U hu
    rw [List.mem_singleton] at hu
    subst U
    simpa only [baseSpace_finrank] using dim
  · rw [plane]
    ext x
    simp
  · intro σ x
    rw [plane]
    have forward (τ : Alg k ≃ₐ[k] Alg k) (z : Vec (Alg k) n) (hz : z∈baseSpace D) :
        extendVec τ.toRingHom z∈baseSpace D := geometricPlaneAction_baseSpace τ D ▸
          (show extendVec τ.toRingHom z∈geometricPlaneAction n τ (baseSpace D) from ⟨z,hz,rfl⟩)
    apply not_congr
    refine ⟨fun hz ↦ ?_,forward σ x⟩
    have back := forward σ.symm _ hz
    have inverse : extendVec σ.symm.toRingHom (extendVec σ.toRingHom x)=x := funext fun i ↦ σ.symm_apply_apply _
    rw [inverse] at back
    exact back

/-- For each fixed ambient dimension the original zeros lost at the
selected endpoint cost at most a constant times the grid side to n−2. -/
theorem residueDeletedGrid (n : ℕ) : ∃ c ≥ (1:ℝ),∀ (k : Type) [Field k] [Fintype k]
    (F : Poly k n),3<ringChar k → geoForm 3 F → exceptionalFour (geometric F) →
    ∃ (L : Vec k n →ₗ[k] Vec k 8) (A : Endpoint k 8 4 4),Function.Surjective L ∧
      F=linearPullback L A.F ∧ A.H=forms (Alg k) ∧ A.normalOpen={u | u 1≠0} ∧
      ∀ (grid : Fin n → Finset (Alg k)) (d : ℕ),1≤d → (∀ i,(grid i).card≤d) →
      CardBound ({x | eval x (geometric F)=0 ∧
        (L.toMatrix'.map (algebraMap k (Alg k))).mulVecLin x∉A.openSet} ∩ gridSet grid)
        (c*(d:ℝ)^(n-2)) := by
  obtain ⟨c,hc,grid⟩ := cubicHyperplane_grid n
  refine ⟨c,hc,?_⟩
  intro k _ _ F char geo model
  obtain ⟨L,A,D,sur,pull,outs,normalOpen,dim,plane,_⟩ := residueOriginalMask F char geo model
  have proper : baseSpace D ≠ ⊤ := by
    intro eq
    rw [←baseSpace_finrank,eq,finrank_top,finrank_fin_fun] at dim
    omega
  refine ⟨L,A,sur,pull,outs,normalOpen,fun T d hd sides ↦ ?_⟩
  apply (grid (Alg k) (geometric F) (geo.1.map _) geo.2 _ proper T d hd sides).subset
  rintro x ⟨⟨zero,out⟩,inside⟩
  exact ⟨⟨zero,Classical.byContradiction fun miss ↦ out (show x∈_ ⁻¹' A.openSet from plane ▸ miss)⟩,inside⟩

end DimensionGrowth.ExceptionalFour
