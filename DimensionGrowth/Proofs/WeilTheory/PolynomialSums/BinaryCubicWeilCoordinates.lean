/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.PolynomialSums.BinaryCubicCharacteristicTwo
public import DimensionGrowth.Proofs.EtaleCohomology.Curves.Coverings.DenominatorPoles
import Mathlib.Tactic

/-! Coefficients of the actual phase and the nonsingularity test for a
binary cubic in characteristic two. Smoothness may be tested on the
geometric leading form; its partials are linear in the two squares. -/

public noncomputable section
open MvPolynomial
open scoped Classical Matrix
namespace DimensionGrowth

variable {k : Type} [Field k]

private theorem binaryCubic_coefficients (F : Poly k 2) (deg : F.totalDegree=3) :
    ∃ a b c d u m v l s w : k,
      homogeneousComponent 3 F=C a*X 0^3+C b*X 0^2*X 1+C c*X 0*X 1^2+C d*X 1^3 ∧
      ∀ z : Vec k 2,eval z F=binaryCubicValue a b c d u m v l s w (z 0) (z 1) := by
  obtain ⟨P,hP,top,_⟩ := binaryForm_univariate _ (homogeneousComponent_mem 3 F)
  obtain ⟨Q,hQ,quad,_⟩ := binaryForm_univariate _ (homogeneousComponent_mem 2 F)
  obtain ⟨V,lin⟩ := homogeneous_one (homogeneousComponent_mem 1 F)
  have eP := congrArg (fun T : Polynomial k ↦ T.homogenize 3)
    (P.as_sum_range_C_mul_X_pow' (show P.natDegree<4 by omega))
  have eQ := congrArg (fun T : Polynomial k ↦ T.homogenize 2)
    (Q.as_sum_range_C_mul_X_pow' (show Q.natDegree<3 by omega))
  rw [top] at eP
  rw [quad] at eQ
  norm_num [Finset.sum_range_succ] at eP eQ
  refine ⟨P.coeff 3,P.coeff 2,P.coeff 1,P.coeff 0,Q.coeff 2,Q.coeff 1,Q.coeff 0,V 0,V 1,F.coeff 0,?_,?_⟩
  · rw [eP];ring
  · intro z
    have eq := sum_homogeneousComponent F
    rw [deg] at eq
    simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,homogeneousComponent_zero] at eq
    conv_lhs => rw [←eq,eP,eQ,lin]
    simp only [binaryCubicValue,linForm,Fin.sum_univ_two,map_add,map_mul,map_pow,eval_C,eval_X]
    ring

private theorem binaryCubic_charTwo_det [Fintype k] [CharP k 2]
    (F : Poly k 2) (deg : F.totalDegree=3) (smooth : singularCone (atInfinity F)⊆{0})
    (a b c d : k) (top : homogeneousComponent 3 F=C a*X 0^3+C b*X 0^2*X 1+C c*X 0*X 1^2+C d*X 1^3) :
    a*d-b*c≠0 := by
  let G := homogeneousComponent 3 F
  let M : Mat k 2 := !![a,c;b,d]
  have two : (2:k)=0 := by exact_mod_cast CharP.cast_eq_zero k 2
  have three : (3:k)=1 := by linear_combination two
  have grads (y : Vec k 2) : eval y (pderiv 0 G)=a*(y 0)^2+c*(y 1)^2 ∧
      eval y (pderiv 1 G)=b*(y 0)^2+d*(y 1)^2 := by
    dsimp only [G]
    rw [top]
    simp [pderiv_X,two,three]
    ring
  have inject : Function.Injective M.mulVec := by
    change Function.Injective M.mulVecLin
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    let y (i : Fin 2) := (frobeniusEquiv k 2).symm (x i)
    have square (i : Fin 2) : y i^2=x i := frobeniusEquiv_symm_pow_p ..
    have eq₀ : a*(y 0)^2+c*(y 1)^2=0 := by
      simpa [M,Matrix.mulVec,dotProduct,Fin.sum_univ_two,square] using congrFun hx 0
    have eq₁ : b*(y 0)^2+d*(y 1)^2=0 := by
      simpa [M,Matrix.mulVec,dotProduct,Fin.sum_univ_two,square] using congrFun hx 1
    have val : eval y G=0 := by
      rw [show G=_ from top]
      simp only [map_add,map_mul,map_pow,eval_C,eval_X]
      linear_combination y 0*eq₀+y 1*eq₁
    have der (i : Fin 2) : eval y (pderiv i G)=0 := by
      fin_cases i
      · exact (grads y).1.trans eq₀
      · exact (grads y).2.trans eq₁
    let ι := algebraMap k (Alg k)
    have geo (P : Poly k 2) : eval (ι ∘ y) (geometric P)=ι (eval y P) := by
      rw [geometric,eval_map,eval₂_comp]
    have origin : ι ∘ y=0 := smooth (show ι ∘ y∈singularCone (atInfinity F) by
      rw [show atInfinity F=geometric G by simp [atInfinity,G,deg]]
      refine ⟨by rw [geo,val,map_zero],fun i ↦ ?_⟩
      change eval (ι ∘ y) (pderiv i (map ι G))=0
      rw [pderiv_map,show map ι (pderiv i G)=geometric (pderiv i G) from rfl,geo,der,map_zero])
    funext i
    have zero : y i=0 := ι.injective (by simpa using congrFun origin i)
    rw [←square i,zero]
    simp
  have unit := (Matrix.isUnit_iff_isUnit_det M).mp (Matrix.mulVec_injective_iff_isUnit.mp inject)
  simpa [M,Matrix.det_fin_two,mul_comm c b] using unit.ne_zero

/-- The full original WEIL1 hypotheses in two variables in cubic
degree and characteristic two. All lower terms, including xy, vary
freely, and the cubic need not split over the field. -/
theorem binaryCubic_charTwo_smoothBound [Fintype k] (ψ : AddChar k ℂ) (nt : ψ≠1)
    (char : ringChar k=2) (F : Poly k 2) (deg : F.totalDegree=3)
    (smooth : singularCone (atInfinity F)⊆{0}) :
    ‖phaseSum ψ Set.univ (fun x ↦ eval x F)‖≤4*residueSize k := by
  let : CharP k 2 := char ▸ ringChar.charP k
  obtain ⟨a,b,c,d,u,m,v,l,s,w,top,formula⟩ := binaryCubic_coefficients F deg
  simpa only [formula] using binaryCubic_charTwo_bound ψ nt a b c d u m v l s w
    (binaryCubic_charTwo_det F deg smooth a b c d top)

end DimensionGrowth
