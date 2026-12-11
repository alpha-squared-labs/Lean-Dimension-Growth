/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagActivePolars
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Threefolds.ThreefoldBadHyperplanes
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.NonruledSurfaceLines

/-! The residual quadratic is nonzero on the geometric quadric span.
Its polar at any direction in the quadratic radical vanishes on that
span, so the boundary chosen by a short radical direction is proper. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

variable {k : Type} [Field k] [CharZero k] {n : ℕ}

theorem normalFlag_residualOnSpan {F : Poly k n} (hom : F.IsHomogeneous 3) {A S H : Submodule k (Vec k n)}
    {R : ℕ} (flag : normalFlag F A S H R) (positive : 0 < R) (a s : Vec k n)
    (ann : ∀ x ∈ S, a ⬝ᵥ x=0) (off : a ⬝ᵥ s ≠ 0) (transverse : s ∉ H) :
    let Q := traceResidualQuadric F a s
    (∃ x ∈ S, eval x Q≠0) ∧ ∀ u ∈ A, ∀ x ∈ S, ((quadricHessian k n Q)*ᵥ u) ⬝ᵥ x=0 := by
  intro Q
  obtain ⟨x,hx,nonzero⟩ := normalFlag_transversePolarWitness flag positive transverse
  refine ⟨⟨x,hx,?_⟩,?_⟩
  · simpa only [Q,traceResidualQuadric_value,ann x hx,zero_mul,sub_zero] using mul_ne_zero off nonzero
  · intro u hu z hz
    have us := flag.1 hu
    have hess := normalFlag_radicalHessian hom flag hu
    have zero : gradientAt F u=0 := funext ((cubicHessian_self_zero_iff hom u).mp (hess u us)).2
    have grad : gradientAt F (z+u)=gradientAt F z := by
      rw [cubicGradient_add hom,cubicHessian_mul_swap hom,hess z hz,zero,add_zero,add_zero]
    have qu : eval u Q=0 := by
      dsimp only [Q]
      rw [traceResidualQuadric_value,ann u us,zero_mul,sub_zero,eval_polar_eq_dot_gradient,zero]
      simp [dot]
    have const : eval (z+u) Q=eval z Q := by
      simp only [Q,traceResidualQuadric_value,ann _ (S.add_mem hz us),ann z hz,zero_mul,sub_zero,
        eval_polar_eq_dot_gradient,grad]
    have inc := quadric_normalIncrement (traceResidualQuadric_homogeneous hom a s) z u
    change eval (z+u) Q=eval z Q+ _+eval u Q at inc
    rw [const,qu,add_zero] at inc
    exact (add_eq_left.mp inc.symm)

omit [CharZero k] in
theorem traceResidualQuadric_baseChange (F : Poly k n) (a s : Vec k n) :
    geometric (traceResidualQuadric F a s) = traceResidualQuadric (geometric F)
      (extendVec (algebraMap k (Alg k)) a) (extendVec (algebraMap k (Alg k)) s) := by
  let ι := algebraMap k (Alg k)
  let lift := extendVec (n:=n) ι
  have dir : geometric (polar F s) = polar (geometric F) (lift s) := by
    simp only [geometric,polar,smul_eq_C_mul,map_sum,map_mul,MvPolynomial.map_C,pderiv_map,lift,ι,extendVec]
  have norm (z : Vec k n) : geometric (linForm z)=linForm (lift z) := by simp [geometric,lift,ι,extendVec,linForm]
  have scalar : ι (a ⬝ᵥ s) = lift a ⬝ᵥ lift s := by simp [lift,extendVec,dotProduct]
  have gradient : lift (gradientAt F s)=gradientAt (geometric F) (lift s) := by
    funext i
    change ι (eval s (pderiv i F))=eval (lift s) (pderiv i (MvPolynomial.map ι F))
    rw [MvPolynomial.map_eval,pderiv_map]; rfl
  change MvPolynomial.map ι (_*_-_*_) = _*_-_*_
  rw [map_sub,map_mul,map_mul,MvPolynomial.map_C,scalar]
  change C _ * geometric (polar F s)-geometric (linForm a)*geometric (linForm (gradientAt F s))=_
  rw [dir,norm,norm,gradient]

omit [CharZero k] in
theorem quadric_normal_baseChange (Q : Poly k n) (u : Vec k n) :
    extendVec (algebraMap k (Alg k)) ((quadricHessian k n Q)*ᵥ u)=
      (quadricHessian (Alg k) n (geometric Q))*ᵥ (extendVec (algebraMap k (Alg k)) u) := by
  let ι := algebraMap k (Alg k)
  have entries (i j) : ι (quadricHessian k n Q i j) = quadricHessian (Alg k) n (geometric Q) i j := by
    change ι (eval 0 (pderiv j (pderiv i Q)))=eval 0 (pderiv j (pderiv i (MvPolynomial.map ι Q)))
    rw [MvPolynomial.map_eval,pderiv_map,pderiv_map]
    apply congrArg (fun v ↦ eval v _)
    funext l; exact map_zero _
  funext i
  change ι (∑ j, (quadricHessian k n Q i j)*(u j)) = ∑ j,(quadricHessian (Alg k) n (geometric Q) i j)*(ι (u j))
  simp only [map_sum,map_mul,entries]

/-- The polynomial boundary used for DIVFLAG is nonzero over the
original field, for any nonzero Hessian normal of the residual. -/
theorem normalFlag_residualNormalWitness {F : Poly k n} (hom : F.IsHomogeneous 3)
    (A W : Submodule k (Vec k n)) {S H : Submodule (Alg k) (Vec (Alg k) n)} {R : ℕ}
    (flag : normalFlag (geometric F) (baseSpace A) S H R) (positive : 0 < R) (a s : Vec k n)
    (span : S ≤ baseSpace W) (ann : ∀ x ∈ S, extendVec (algebraMap k (Alg k)) a ⬝ᵥ x=0)
    (off : a ⬝ᵥ s≠0) (transverse : extendVec (algebraMap k (Alg k)) s ∉ H) {u : Vec k n} (hu : u ∈ A) :
    let Q := traceResidualQuadric F a s
    let v := (quadricHessian k n Q)*ᵥ u
    v ≠ 0 → ∃ x ∈ W ⊓ (dotProductEquiv k _ v).ker, eval x Q≠0 := by
  intro Q v nz
  let ι := algebraMap k (Alg k)
  let lift := extendVec (n:=n) ι
  have off' : lift a ⬝ᵥ lift s ≠ 0 := fun eq ↦ off (ι.injective (by
    change ι (∑ i,a i*s i) = ι 0
    simpa only [map_sum,map_mul,map_zero,lift,extendVec,dotProduct] using eq))
  have geom : geometric Q=traceResidualQuadric (geometric F) (lift a) (lift s) := traceResidualQuadric_baseChange F a s
  have geomHom : (geometric F).IsHomogeneous 3 := hom.map ι
  obtain ⟨⟨z,hz,nonzero⟩,kills⟩ := normalFlag_residualOnSpan geomHom flag positive (lift a) (lift s) ann off' transverse
  rw [← geom] at nonzero kills
  have lifted : lift u ∈ baseSpace A := Submodule.subset_span ⟨u,hu,rfl⟩
  have root := kills _ lifted _ hz
  rw [← quadric_normal_baseChange Q u] at root
  by_contra! van
  apply nonzero
  apply baseSpace_vanishesOn _ Q van z
  rw [baseSpace_intersection,normalKernel_baseChange nz]
  exact ⟨span hz,root⟩

end DimensionGrowth
