/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilRootPolar
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.QuotientConeCounts
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalPencil
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Algebra.MvPolynomial.Funext

/-! The polar of an actual difference is ternary of rank three when
the normal square coefficient is nonzero and the residual covector
does not vanish on S. If the square coefficient vanishes, the split
polar has rank at most two. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth
namespace PencilRootCoordinates

variable {k : Type} [Field k] [CharZero k] {n : ℕ} {S : Submodule k (Vec k n)}
    (P : PencilRootCoordinates S) {F : Poly k n}

omit [CharZero k] in
private theorem residualCoordinates_onto (l : Vec k n) {z : Vec k n} (zs : z∈S) (nz : l ⬝ᵥ z≠0) :
    Function.Surjective (Matrix.of ![P.a,l,P.t]).mulVec := by
  obtain ⟨av,tv,aw,tw⟩ := P.normalValues
  obtain ⟨az,tz⟩ := (P.mem_tangent z).mp zs
  intro x
  let y := x 0 • P.w+x 2 • P.v
  let c := (x 1-l ⬝ᵥ y)/(l ⬝ᵥ z)
  refine ⟨y+c • z,?_⟩
  funext i
  fin_cases i
  · change P.a ⬝ᵥ (y+c • z)=x 0
    simp [y,dotProduct_add,dotProduct_smul,av,aw,az]
  · change l ⬝ᵥ (y+c • z)=x 1
    rw [dotProduct_add,dotProduct_smul,smul_eq_mul,show c*(l ⬝ᵥ z)=x 1-l ⬝ᵥ y from
      div_mul_cancel₀ _ nz]
    ring
  · change P.t ⬝ᵥ (y+c • z)=x 2
    simp [y,dotProduct_add,dotProduct_smul,tv,tw,tz]

private theorem ternarySplit_effective (c : k) (nc : c≠0) :
    effective ((X 0*X 1+C c*X 2^2) : Poly k 3)=3 := by
  let G : Poly k 3 := X 0*X 1+C c*X 2^2
  have hom : G.IsHomogeneous 2 := ((isHomogeneous_X k 0).mul (isHomogeneous_X k 1)).add
    (by simpa using ((isHomogeneous_X k (2:Fin 3)).pow 2).C_mul c)
  have mat : quadricHessian k 3 G=!![0,1,0; 1,0,0; 0,0,2*c] := by
    ext i j
    change eval 0 (pderiv j (pderiv i G))=_
    fin_cases i <;> fin_cases j <;> simp [G,pow_two,pderiv_X] <;> ring
  change effective G=3
  rw [←quadricHessian_rank_effective hom]
  apply Matrix.rank_of_det_ne_zero
  rw [mat,Matrix.det_fin_three]
  simpa using mul_ne_zero (by norm_num : (2:k)≠0) nc

/-- Off the common radical the residual covector gives a third
independent coordinate. This decides the rank for a nonzero square. -/
theorem rootPolar_rankThree (hom : F.IsHomogeneous 3) (van : ∀ x∈S, eval x F=0)
    {u : Vec k n} (hu : u∈P.firstRadical F) (outside : u∉pencilTangentRadical F S)
    (nonzero : P.squareCoefficient F u≠0) : (hessian F u).rank=3 := by
  classical
  let l := P.residualNormal F u
  let c := P.squareCoefficient F u
  obtain ⟨z,zs,nz⟩ : ∃ z∈S, l ⬝ᵥ z≠0 := by
    by_contra! all
    exact outside ((P.residualNormal_vanish_iff hom van hu).mp all)
  let L := (Matrix.of ![P.a,l,P.t]).mulVecLin
  let G : Poly k 3 := X 0*X 1+C c*X 2^2
  have quotient := surjectiveQuotient_effective L (P.residualCoordinates_onto l zs nz)
    (F:=polar F u) (G:=G) (fun x ↦ by
      rw [P.rootPolar_identity hom van hu]
      have val (s : Vec k n) : eval x (linForm s)=s ⬝ᵥ x := by simp [linForm,dotProduct]
      simp only [G,map_add,map_mul,map_pow,eval_C,eval_X,val]
      rfl)
  rw [←cubicHessianMap_apply hom]
  exact (quadricHessian_rank_effective (cubicPolar_homogeneous hom u)).trans
    (quotient.trans (ternarySplit_effective c nonzero))

/-- The zero-square directions all give polars on at most two
coordinates, including when the split form is a square or zero. -/
theorem rootPolar_splitRank (hom : F.IsHomogeneous 3) (van : ∀ x∈S, eval x F=0)
    {u : Vec k n} (hu : u∈P.firstRadical F) (zero : P.squareCoefficient F u=0) :
    polar F u=linForm P.a*linForm (P.residualNormal F u) ∧ effective (polar F u)≤2 := by
  have factor := P.rootPolar_identity hom van hu
  rw [zero,map_zero,zero_mul,add_zero] at factor
  refine ⟨factor,?_⟩
  let L := (Matrix.of ![P.a,P.residualNormal F u]).mulVecLin
  let G : Poly k 2 := X 0*X 1
  have eq : polar F u=linearPullback L G := MvPolynomial.funext fun x ↦ by
    rw [factor,eval_linearPullback]
    have val (s : Vec k n) : eval x (linForm s)=s ⬝ᵥ x := by simp [linForm,dotProduct]
    simp only [G,map_mul,val,eval_X]
    rfl
  exact eq ▸ effective_pullback_le L G

end PencilRootCoordinates
end DimensionGrowth
