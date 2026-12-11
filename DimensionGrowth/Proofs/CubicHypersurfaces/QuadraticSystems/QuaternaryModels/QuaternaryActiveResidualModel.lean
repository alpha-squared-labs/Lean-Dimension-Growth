/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryTernaryResidual
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.SixOutputs.SixTernaryFullEndpoints
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.SixOutputs.SixTernarySquareModel
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryDifferential
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricRanks
import DimensionGrowth.Proofs.Algebra.Polynomials.LeadingForm

/-! The rational model `a·xxᵀ+c z³+z²ℓ(x)` for the endpoint incidence estimates for quadratic
outputs. The first of the four normal coordinates is `z`. The two nonzero monomial types can be
treated together in every characteristic greater than three. -/

@[expose] public noncomputable section
open Matrix MvPolynomial Module
namespace DimensionGrowth

variable {k : Type} [Field k]

def activeSquareNormal (c : k) (l : Vec k 3) : NormalForms k 4 6 where
  outputs := fun i ↦ rename Fin.succ (sixTernarySquare X i)
  quadratic i := by exact ((squareNormalForms k).quadratic i).rename_isHomogeneous
  independent := by
    exact (squareNormalForms k).independent.map' (rename Fin.succ).toLinearMap
      (LinearMap.ker_eq_bot.mpr (rename_injective _ (Fin.succ_injective 3)))
  residual := C c*X 0^3+X 0^2*linForm (Fin.cons 0 l)
  cubic := by
    have lin : (linForm (Fin.cons 0 l)).IsHomogeneous 1 :=
      IsHomogeneous.sum _ _ 1 fun i _ ↦ (isHomogeneous_X k i).C_mul _
    exact ((isHomogeneous_X_pow (R:=k) 0 3).C_mul c).add ((isHomogeneous_X_pow (R:=k) 0 2).mul lin)

theorem activeSquare_output (c : k) (l : Vec k 3) (x : Vec k 4) :
    (activeSquareNormal c l).mapValue x=sixTernarySquare (Fin.tail x) := by
  funext i
  change eval x (rename Fin.succ (sixTernarySquare X i))=_
  rw [eval_rename]
  exact square_eval _ _

theorem activeSquare_residual (c : k) (l : Vec k 3) (x : Vec k 4) :
    eval x (activeSquareNormal c l).residual=c*(x 0)^3+(x 0)^2*dot l (Fin.tail x) := by
  simp only [activeSquareNormal,map_add,map_mul,map_pow,eval_C,eval_X]
  have val : eval x (linForm (Fin.cons 0 l))=dot l (Fin.tail x) := by
    simp [linForm,dot,Fin.sum_univ_succ,Fin.tail]
  rw [val]

theorem activeSquare_residualGradient (c : k) (l : Vec k 3) (x : Vec k 4) :
    gradientAt (activeSquareNormal c l).residual x 0=3*c*(x 0)^2+2*(x 0)*dot l (Fin.tail x) ∧
    ∀ i : Fin 3,gradientAt (activeSquareNormal c l).residual x i.succ=(x 0)^2*l i := by
  have val : eval x (linForm (Fin.cons 0 l))=dot l (Fin.tail x) := by simp [linForm,dot,Fin.sum_univ_succ,Fin.tail]
  constructor
  · simp [activeSquareNormal,gradientAt,pderiv_linForm,val]
    ring
  · intro i
    simp [activeSquareNormal,gradientAt,pderiv_linForm,pderiv_X_of_ne (Fin.succ_ne_zero i).symm]

/-- The Jacobian is the ternary square differential on the last three
coordinates. Its `z` column vanishes identically in every frame point. -/
theorem activeSquare_jacobian [NeZero (2:k)] (c : k) (l : Vec k 3) (x : Vec k 4) :
    (∀ a : Vec k 6,((jacobian (activeSquareNormal c l).outputs x)ᵀ *ᵥ a) 0=0) ∧
    (Fin.tail x=0 → jacobian (activeSquareNormal c l).outputs x=0) ∧
    (Fin.tail x≠0 → (jacobian (activeSquareNormal c l).outputs x).rank=3) := by
  let M := activeSquareNormal c l
  let P : Vec k 4 →ₗ[k] Vec k 3 := LinearMap.funLeft k k Fin.succ
  have sur : Function.Surjective P := fun u ↦ ⟨Fin.cons 0 u,funext fun i ↦ Fin.cons_succ (α:=fun _ : Fin 4 ↦ k) 0 u i⟩
  have J : (jacobian M.outputs x).mulVecLin=(squareDifferential (P x)).comp P := by
    apply LinearMap.ext
    intro v
    have chord := M.quadraticValue_chord x v
    simp only [M,activeSquare_output] at chord
    apply smul_right_injective (Vec k 6) (NeZero.ne (2:k))
    change (2:k) • ((jacobian (activeSquareNormal c l).outputs x) *ᵥ v)=(2:k) • squareDifferential (P x) (P v)
    rw [←chord]
    funext i
    fin_cases i <;> simp [sixTernarySquare,squareDifferential,P,Fin.tail] <;> ring
  constructor
  · intro a
    have col := DFunLike.congr_fun J (Pi.single 0 1)
    have kill : P (Pi.single 0 1)=0 := by funext i;simp [P]
    rw [LinearMap.comp_apply,kill,map_zero,mulVecLin_apply,mulVec_single_one] at col
    change ∑ j,(jacobian M.outputs x).col 0 j*a j=0
    rw [col];simp
  constructor
  · intro zero
    have raw : squareDifferential (P x)=0 := by
      apply LinearMap.ext
      intro y
      change squareDifferential (Fin.tail x) y=0
      rw [zero]
      ext i;fin_cases i <;> simp [squareDifferential]
    ext i j
    have row := DFunLike.congr_fun J (Pi.single j 1)
    rw [raw,LinearMap.comp_apply,LinearMap.zero_apply,mulVecLin_apply,mulVec_single_one] at row
    exact congrFun row i
  · intro nz
    rw [←Matrix.finrank_range_mulVecLin,J,LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr sur)]
    exact (LinearMap.finrank_range_of_inj (squareDifferential_injective _ nz)).trans (finrank_fin_fun k)

/-- Equal values of the complete ternary square differ by at most a
single simultaneous sign. -/
theorem completeSquare_eq_sign {x y : Vec k 3} (eq : sixTernarySquare x=sixTernarySquare y) : y=x ∨ y= -x := by
  have h := congrArg (sixTernarySymmetric (k:=k)) eq
  rw [sixTernarySymmetric_square,sixTernarySymmetric_square] at h
  have pair (i j) : x i*x j=y i*y j := congrFun (congrFun h i) j
  by_cases zero : x=0
  · left
    subst x
    exact funext fun i ↦ mul_self_eq_zero.mp (by simpa using (pair i i).symm)
  obtain ⟨i,ni⟩ := Function.ne_iff.mp zero
  have same : (y i)^2=(x i)^2 := by simpa [pow_two] using (pair i i).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp same with plus | minus
  · left
    exact funext fun j ↦ mul_left_cancel₀ ni (by simpa [plus] using (pair i j).symm)
  · right
    refine funext fun j ↦ mul_left_cancel₀ ni ?_
    have atj := pair i j
    rw [minus] at atj
    change x i*y j=x i*(-x j)
    linear_combination atj

/-- On equal gradients, the fourth derivative supplies one of two
linear equations once the simultaneous ternary sign has been fixed. -/
theorem activeSquare_signedPair [NeZero (2:k)] (c : k) (l : Vec k 3) (x y : Vec k 4) (a b : Vec k 6)
    (out : (activeSquareNormal c l).mapValue x=(activeSquareNormal c l).mapValue y)
    (grad : let M := activeSquareNormal c l
      (jacobian M.outputs x)ᵀ *ᵥ a+gradientAt M.residual x=(jacobian M.outputs y)ᵀ *ᵥ b+gradientAt M.residual y) :
    ∃ s : k,(s=1 ∨ s= -1) ∧ Fin.tail y=s • Fin.tail x ∧
      (x 0-s*y 0)*(3*c*(x 0+s*y 0)+2*dot l (Fin.tail x))=0 := by
  rw [activeSquare_output,activeSquare_output] at out
  have h := congrFun grad 0
  simp only [Pi.add_apply,(activeSquare_jacobian c l x).1,(activeSquare_jacobian c l y).1,zero_add,
    (activeSquare_residualGradient c l x).1,(activeSquare_residualGradient c l y).1] at h
  rcases completeSquare_eq_sign out with same | neg
  · refine ⟨1,Or.inl rfl,by simpa only [one_smul] using same,?_⟩
    rw [same] at h
    linear_combination h
  · refine ⟨-1,Or.inr rfl,by simpa only [neg_one_smul] using neg,?_⟩
    rw [neg,show dot l (-Fin.tail x)= -dot l (Fin.tail x) from dotProduct_neg ..] at h
    linear_combination h

/-- Over the common radical the first derivatives of a nonzero
residual force equality of the two squared radical coordinates. -/
theorem activeSquare_axisPair [NeZero (2:k)] [NeZero (3:k)] (c : k) (l : Vec k 3) (active : c≠0 ∨ l≠0)
    (x y : Vec k 4) (a b : Vec k 6) (xzero : Fin.tail x=0)
    (out : (activeSquareNormal c l).mapValue x=(activeSquareNormal c l).mapValue y)
    (grad : let M := activeSquareNormal c l
      (jacobian M.outputs x)ᵀ *ᵥ a+gradientAt M.residual x=(jacobian M.outputs y)ᵀ *ᵥ b+gradientAt M.residual y) :
    Fin.tail y=0 ∧ (x 0)^2=(y 0)^2 := by
  obtain ⟨s,_,tail,_⟩ := activeSquare_signedPair c l x y a b out grad
  have yz : Fin.tail y=0 := by rw [tail,xzero,smul_zero]
  refine ⟨yz,?_⟩
  have h := grad
  dsimp only at h
  rw [(activeSquare_jacobian c l x).2.1 xzero,(activeSquare_jacobian c l y).2.1 yz,
    transpose_zero,zero_mulVec,zero_mulVec,zero_add,zero_add] at h
  rcases active with cc | ll
  · have axis := congrFun h 0
    rw [(activeSquare_residualGradient c l x).1,(activeSquare_residualGradient c l y).1,xzero,yz,
      show dot l 0=0 from dotProduct_zero _,mul_zero,mul_zero,add_zero,add_zero] at axis
    exact mul_left_cancel₀ (mul_ne_zero (NeZero.ne (3:k)) cc) axis
  · obtain ⟨i,ni⟩ := Function.ne_iff.mp ll
    have axis := congrFun h i.succ
    rw [(activeSquare_residualGradient c l x).2,(activeSquare_residualGradient c l y).2] at axis
    exact mul_right_cancel₀ ni axis

end DimensionGrowth
