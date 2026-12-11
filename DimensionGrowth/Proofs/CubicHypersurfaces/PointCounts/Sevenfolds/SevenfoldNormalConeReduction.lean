/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldFibrePlaneQuadrics
import Mathlib.Algebra.MvPolynomial.Funext

/-! In the linear singular four-space branch of the cubic sevenfold classification the only
remaining non-determinantal normal image is the split quadric cone.
Its first three coordinates are the binary Veronese quadrics, and its
base is infinite in the actual four normal variables. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

private theorem normalFibreQuadric_nonsingular {k : Type} [Field k] [CharZero k] {d : k} (nd : d≠0) :
    (quadricHessian k 4 (normalFibreQuadric d)).det≠0 := by
  let A := quadricHessian k 4 (normalFibreQuadric d)
  have entries : A=!![0,0,0,1; 0,-2,0,0; 0,0,-2*d,0; 1,0,0,0] := by
    ext i j
    change eval 0 (pderiv j (pderiv i (normalFibreQuadric d)))=_
    fin_cases i <;> fin_cases j <;> simp [normalFibreQuadric,pow_two,pderiv_X] <;> ring
  have inj : Function.Injective A.mulVecLin := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (by
    intro x zero
    have coords : A*ᵥx=![x 3,-2*x 1,-2*d*x 2,x 0] := by
      rw [entries]; funext i; fin_cases i <;> simp [mulVec,dotProduct,Fin.sum_univ_four]
    change A*ᵥx=0 at zero
    rw [coords] at zero
    have a : x 3=0 := congrFun zero 0
    have b : -2*x 1=0 := congrFun zero 1
    have c : -2*d*x 2=0 := congrFun zero 2
    have e : x 0=0 := congrFun zero 3
    have nz : (-2:k)≠0 := by norm_num
    have b' := (mul_eq_zero.mp b).resolve_left nz
    have c' := (mul_eq_zero.mp c).resolve_left (mul_ne_zero nz nd)
    funext i; fin_cases i <;> assumption))
  exact ((Matrix.mulVec_injective_iff_isUnit.mp inj).map Matrix.detMonoidHom).ne_zero

/-- Over the algebraic closure of any characteristic-zero ground field,
the actual sevenfold with a maximal linear singular four-space is either
a rank-one determinant section or has an essential binary-Veronese
normal system with one remaining quadratic output. -/
theorem sevenfold_linearSpan_coneReduction {K : Type} [Field K] [CharZero K] {F : Poly K 9}
    (geo : geoForm 3 F) (large : 8≤effective F) (image : affineDim (gaussCone (geometric F))≤5)
    (sing : affineDim (singularCone (geometric F))=5) (span : spanCase F 4) :
    determinantSection (geometric F) 1 ∨
      ∃ N : NormalForms (Alg K) 4 4,N.hasModel (geometric F) ∧
        (∀ p,(∀ i,p∈vertex (N.outputs i)) → p=0) ∧ N.base.Infinite ∧
        ∃ (r : Alg K) (a b : Poly (Alg K) 4),r≠0 ∧ a.IsHomogeneous 1 ∧ b.IsHomogeneous 1 ∧
          N.outputs 0=C r*a^2 ∧ N.outputs 1=C r*a*b ∧ N.outputs 3=C r*b^2 := by
  let k := Alg K
  obtain ⟨s,M,model,size,upper,_,ess,prim⟩ := sevenfold_linearSpan_normalBase geo large image sing span
  have hom : (geometric F).IsHomogeneous 3 := geo.1.map _
  have on := cubicGaussImage_hessianRank hom geo.2 (dimAtMost_of_affineDim_le _ (d:=5) image)
  obtain ⟨l,m,skew⟩ := quaternaryNormal_skewFibreLines hom on M model (by omega) upper ess prim
  obtain ⟨rfl,T,identity⟩ := quaternaryNormal_quadricCoordinates M (by omega) upper l m skew
  obtain ⟨N,pres,essential,values⟩ := fourOutput_changeCoordinates M model ess T
  have relation : aeval N.outputs (normalFibreQuadric l.coefficient)=0 := by
    apply MvPolynomial.funext
    intro x
    have test := congrArg (aeval (R:=k) x) identity
    rw [comp_aeval_apply,map_zero] at test
    change eval (M.mapValue x) (linearPullback T.toLinearMap _)=0 at test
    rw [eval_linearPullback] at test
    change aeval (R:=k) x (aeval N.outputs _)=eval x 0
    rw [comp_aeval_apply,map_zero]
    change eval (N.mapValue x) _=0
    rw [values]; exact test
  by_cases d : l.coefficient=0
  · have base := quaternaryNormal_infiniteBase hom on M model (by decide) upper ess prim
    have same : N.base=M.base := Set.ext fun p ↦ by
      change N.mapValue p.rep=0 ↔ M.mapValue p.rep=0
      rw [values]; exact T.map_eq_zero_iff
    let I : Fin 3 → Fin 4 := ![0,1,3]
    have inj : Function.Injective I := by decide
    have eq : (N.outputs ∘ I) 0*(N.outputs ∘ I) 2=(N.outputs ∘ I) 1^2 := by
      change N.outputs 0*N.outputs 3=N.outputs 1^2
      simpa [normalFibreQuadric,d,sub_eq_zero] using relation
    obtain ⟨r,a,b,nr,ha,hb,q₀,q₁,q₃⟩ := threeQuadrics_coneFactors (N.outputs ∘ I) (fun i ↦ N.quadratic (I i))
      (N.independent.comp I inj) eq
    exact Or.inr ⟨N,pres,essential,same ▸ base,r,a,b,nr,ha,hb,q₀,q₁,q₃⟩
  exact Or.inl (sevenfold_smoothQuadric_determinantSection hom on N pres essential
    (normalFibreQuadric_homogeneous _) (normalFibreQuadric_nonsingular d) relation)

end DimensionGrowth
