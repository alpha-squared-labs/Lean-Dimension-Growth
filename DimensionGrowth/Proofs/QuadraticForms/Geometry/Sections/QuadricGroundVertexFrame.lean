/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.PointBounds.QuadricNonDescendedCommonSpace
public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricGroundNormalFrame
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals

/-! On the section vertex every tangential polar is divisible by the
original equation of the hyperplane. This gives a ground linear map
in place of the tuple of quadratic outputs. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

private theorem quadric_zeroHyperplane_factor {k : Type} [Field k] [NeZero (2:k)] {m : ℕ}
    {Q : Poly k (m+1)} (hom : Q.IsHomogeneous 2)
    (van : ∀ t : Vec k (m+1),t 0=0 → eval t Q=0) :
    ∃ g : Vec k (m+1) →ₗ[k] k,∀ t,eval t Q=t 0*g t := by
  let e : Vec k (m+1) := Pi.single 0 1
  let a := (quadricHessian k (m+1) Q)*ᵥe
  let p := LinearMap.proj (R:=k) (φ:=fun _ : Fin (m+1) ↦ k) 0
  refine ⟨dotProductEquiv k _ a-eval e Q • p,fun t ↦ ?_⟩
  have h := quadric_normalIncrement hom t ((-t 0) • e)
  rw [van _ (by simp [e]),mulVec_smul,smul_dotProduct,smul_eq_mul,hom.eval_smul] at h
  change eval t Q=t 0*(a ⬝ᵥ t-eval e Q*t 0)
  dsimp only [a]
  linear_combination -h

theorem sectionVertex_groundNormalFrame {k : Type} [Field k] [NeZero (2:k)] [NeZero (3:k)]
    {N m n r : ℕ} {F : Poly k n} (hom : F.IsHomogeneous 3)
    {A D H : Submodule k (Vec k n)} (flag : normalFlag F A D H r)
    (width : finrank k D=N) (ambient : N+(m+1)=n) (vertex : D≤sectionVertexSpace F H) :
    ∃ (E : Vec k n ≃ₗ[k] (Vec k N × Vec k (m+1))) (M : Mat k N)
      (B : Vec k (m+1) →ₗ[k] Vec k N) (C : Poly k (m+1)),
      M.IsSymm ∧ M.rank=r ∧ C.IsHomogeneous 3 ∧
      (∀ v,v∈D ↔ (E v).2=0) ∧ (∀ v,v∈H ↔ (E v).2 0=0) ∧
      ∀ x t,eval (E.symm (x,t)) F=t 0*quad M x+t 0*dot x (B t)+eval t C := by
  obtain ⟨E,M,Q,C,sym,rk,bh,ch,span,hyper,form,polar⟩ := normalFlag_groundNormalFrame hom flag width ambient
  have van (i : Fin N) (t : Vec k (m+1)) (ht : t 0=0) : eval t (Q i)=0 := by
    have xin := (span (E.symm (Pi.single i 1,0))).mpr (by rw [E.apply_symm_apply])
    have tin := (hyper (E.symm (0,t))).mpr (by rwa [E.apply_symm_apply])
    have eq := (polar (Pi.single i 1) t).symm.trans ((vertex xin).2 _ tin)
    simpa only [single_dotProduct,one_mul] using eq
  choose l fac using fun i ↦ quadric_zeroHyperplane_factor (bh i) (van i)
  let B := LinearMap.pi l
  refine ⟨E,M,B,C,sym,rk,ch,span,hyper,fun x t ↦ ?_⟩
  rw [form]
  have same : (fun i ↦ eval t (Q i))=t 0 • B t := funext fun i ↦ fac i t
  rw [same]
  change _ + (t 0 • B t) ⬝ᵥ x + _=_ + t 0*(x ⬝ᵥ B t)+_
  rw [smul_dotProduct,smul_eq_mul,dotProduct_comm (B t) x]

/-- The four-normal form for the actual residue field on the nonsingular
one-output branch. The original geometric span need not descend. -/
theorem quadricOneBinary_groundVertexFrame {k : Type} [Field k] [IsGalois k (Alg k)]
    [NeZero (2:k)] [NeZero (3:k)] [NeZero (2:Alg k)] {N n R : ℕ} {F : Poly k n}
    (hom : F.IsHomogeneous 3) {A E S : Submodule (Alg k) (Vec (Alg k) n)} {H : Submodule k (Vec k n)}
    (flag : normalFlag (geometric F) A S (baseSpace H) R) (width : finrank (Alg k) S+3=n)
    (one : oneBinaryOutput (geometric F) E S (baseSpace H)) (ambient : N+4=n) :
    ∃ (L : Vec k n ≃ₗ[k] (Vec k N × Vec k 4)) (M : Mat k N)
      (B : Vec k 4 →ₗ[k] Vec k N) (C : Poly k 4),
      M.IsSymm ∧ M.rank≤R ∧ R≤M.rank+2 ∧ C.IsHomogeneous 3 ∧
      (∀ v,v∈sectionVertexSpace F H ↔ (L v).2=0) ∧ (∀ v,v∈H ↔ (L v).2 0=0) ∧
      ∀ x t,eval (L.symm (x,t)) F=t 0*quad M x+t 0*dot x (B t)+eval t C := by
  obtain ⟨ker,sz⟩ := oneBinaryOutput_sectionVertex_of_odd (hom.map _) one
  have eq := (sectionVertex_baseChange_of_odd F hom H).trans ker
  have dim : finrank k (sectionVertexSpace F H)+1=finrank (Alg k) S := by rwa [←eq,baseSpace_finrank] at sz
  obtain ⟨D,r,ground,lo,hi⟩ := normalFlag_groundHyperplaneRestriction hom flag (eq ▸ one.1) dim
  obtain ⟨L,M,B,C,sym,rk,ch,dirs,hyper,form⟩ := sectionVertex_groundNormalFrame (m:=3) hom ground
    (show finrank k (sectionVertexSpace F H)=N by omega) ambient le_rfl
  exact ⟨L,M,B,C,sym,rk ▸ lo,rk ▸ hi,ch,dirs,hyper,form⟩

end DimensionGrowth
