/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.QuadraticEndpointCrossRank
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointFibreWeightedCount
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannIncidence
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.FlagFieldsOfDefinition

/-! A possibly degenerate rational quadratic sum, tested on a
geometric totally isotropic subspace of dimension f. Its nonzero
amplitude is charged to the dimension of the actual affine fibre of
the free-coordinate equations. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] {n m f h : ℕ}

/-- Translating a nonempty linear fibre identifies its affine
dimension with the nullity, including for an offset outside the
ground field of a family of fibres. -/
theorem endpointLinearFibre_affineDim [Infinite k] (L : Vec k n →ₗ[k] Vec k m) (v : Vec k m)
    (nonempty : ({x | L x = v} : Set (Vec k n)).Nonempty) :
    affineDim {x | L x = v} = (finrank k L.ker : WithBot ℕ∞) := by
  let S := {x | L x = v}
  obtain ⟨u,hu⟩ := nonempty
  have upper := affineDim_le_of_dimAtMost (affineLinearFibre_dimension L v)
  apply upper.antisymm
  let F (i : Fin n) : Poly k (n+0) := X (i.castAdd 0)-C (u i)
  have image : (L.ker : Set _) ⊆ parametrizedImage S F := by
    intro y hy
    refine ⟨y+u,show L (y+u) = v by rw [map_add,show L y = 0 from hy,show L u = v from hu,zero_add],
      Fin.elim0,funext (fun i ↦ ?_)⟩
    simp [F]
  have low := (affineDim_mono image).trans (parametrizedImage_dimension S F)
  simpa only [subspace_affineDim,Nat.cast_zero,add_zero] using low

private theorem endpointMatrix_baseRank (A : Matrix (Fin m) (Fin n) k) :
    (A.map (algebraMap k (Alg k))).rank = A.rank := by
  have ext := planeFieldExtension_frame (L := Alg k) A.row
  calc
    _ = finrank (Alg k) (planeFieldExtension (Alg k) (Submodule.span k (Set.range A.row))) := by
      rw [ext,←Matrix.finrank_span_range_row]; rfl
    _ = _ := (planeFieldExtension_finrank ..).trans A.finrank_span_range_row

/-- The free equations for a geometric symmetric block. The scalar
-1/2 recovers the actual stationary equation 2 M y + v_free = 0. -/
def endpointQuadraticFreeFibre (M : Matrix (Fin f) (Fin h) k) (v : Vec k f) : Set (Vec k h) :=
  {y | M *ᵥ y = (-(2:k)⁻¹) • v}

/-- A nonzero original quadratic sum supplies a point on the geometric
free-coordinate fibre. Its amplitude is at most q^(f+d) for that
fibre's *actual* dimension d=h-rank(M). Arbitrary invertible
geometric coordinate and covector changes are permitted. -/
theorem endpointQuadratic_geometricSlice [Fintype k] (ψ : AddChar k ℂ) (nontriv : ψ ≠ 1)
    (odd : ringChar k ≠ 2) (A : Mat k (f+h)) (symm : A.IsSymm) (v : Vec k (f+h))
    (e P : Vec (Alg k) (f+h) ≃ₗ[Alg k] (Vec (Alg k) f × Vec (Alg k) h))
    (M : Matrix (Fin f) (Fin h) (Alg k)) (D : Mat (Alg k) h) :
    let ι := algebraMap k (Alg k)
    let Y := endpointQuadraticFreeFibre M (P (extendVec ι v)).1
    let S := phaseSum ψ Set.univ (fun a ↦ quad A a+dot v a)
    (∀ x y, P ((A.map ι) *ᵥ (e.symm (x,y))) = (M *ᵥ y,Mᵀ *ᵥ x + D *ᵥ y)) →
    S ≠ 0 → Y.Nonempty ∧ affineDim Y = (h-M.rank : ℕ) ∧ ‖S‖ ≤ residueSize k^(f+(h-M.rank)) := by
  intro ι Y S blocks nonzero
  have gauss := quadratic_rank_radical ψ nontriv odd A symm v
  have compatible (w : Vec k (f+h)) (hw : A *ᵥ w = 0) : dot v w = 0 := by
    by_contra ne
    exact nonzero (gauss.2 ⟨w,hw,ne⟩)
  obtain ⟨a,ha⟩ := (endpointQuadratic_compatibility_iff A symm v).1 compatible
  let z := e (extendVec ι a)
  have ext : (A.map ι) *ᵥ extendVec ι a = extendVec ι v := by
    funext i
    change ((A.map ι) *ᵥ (ι ∘ a)) i = ι (v i)
    rw [←ι.map_mulVec,ha]
  have on : M *ᵥ z.2 = (P (extendVec ι v)).1 := by
    have eq := congrArg Prod.fst (blocks z.1 z.2)
    rw [show e.symm (z.1,z.2) = extendVec ι a from e.symm_apply_apply _,ext] at eq
    exact eq.symm
  have mem : Y.Nonempty := ⟨(-(2:Alg k)⁻¹) • z.2,by change M *ᵥ (_ • _) = _; rw [Matrix.mulVec_smul,on]⟩
  have nullity := M.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,finrank_fin_fun] at nullity
  change M.rank + finrank (Alg k) M.mulVecLin.ker = h at nullity
  have nk : finrank (Alg k) M.mulVecLin.ker = h-M.rank := by omega
  refine ⟨mem,?_,?_⟩
  · exact (endpointLinearFibre_affineDim M.mulVecLin _ mem).trans (congrArg (fun d : ℕ ↦ (d : WithBot ℕ∞)) nk)
  · let L := P.toLinearMap.comp ((A.map ι).mulVecLin.comp e.symm.toLinearMap)
    have rank := endpointQuadratic_crossRank M D L blocks
    have transfer : finrank (Alg k) L.range = A.rank := by
      change finrank _ ((P.toLinearMap.comp ((A.map ι).mulVecLin.comp e.symm.toLinearMap)).range) = _
      rw [LinearMap.range_comp,P.finrank_map_eq,LinearMap.range_comp_of_range_eq_top _ e.symm.range,Matrix.finrank_range_mulVecLin]
      exact endpointMatrix_baseRank A
    rw [transfer] at rank
    rw [show ‖S‖ = residueSize k^(((f+h:ℕ):ℝ)-A.rank/2) from gauss.1 compatible,←Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by
      change (1:ℝ) ≤ (Fintype.card k:ℝ)
      exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos (α := k))))
    have le : M.rank ≤ h := by omega
    push_cast [Nat.cast_sub le]
    have rr : (2:ℝ)*M.rank ≤ A.rank := by exact_mod_cast rank
    linarith

end DimensionGrowth
