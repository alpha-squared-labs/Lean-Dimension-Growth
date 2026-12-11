/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.BinarySquareSpaceSharp
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineSurfaceRemaining
import DimensionGrowth.Proofs.AlgebraicGeometry.MinimalDegree.Classification.MinimalCubicMatrixGraph
import Mathlib.Algebra.MvPolynomial.Funext

/-! The rank-three quadric cone of the single-line count with surface image supplies a geometric
three-space translating the original cubic by all binary quadrics. -/
@[expose] public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth.BinaryOutputCoordinates
variable {k : Type} [Field k] [Infinite k] {n : ℕ}

/-- The three marked combinations of the original gradients really do
give a free three-space on the original cubic, including its vertex. -/
theorem hasBinarySquareOutputs_squareSpace (M : NormalForms k 4 4) (F : Poly k n)
    (model : M.hasModel F) (square : M.hasBinarySquareOutputs) :
    ∃ U : Submodule k (Vec k n),finrank k U=3 ∧ squareSpace F U := by
  obtain ⟨πw,onto,eq⟩ := model
  obtain ⟨c,s,a,b,ci,ns,ha,hb,q0,q1,q2⟩ := square
  simp only [Function.comp_apply] at q0 q1 q2
  let H := Fintype.linearCombination k M.outputs ∘ c
  have ind : LinearIndependent k H := ci.map' _ (LinearMap.ker_eq_bot.mpr M.independent.fintypeLinearCombination_injective)
  let P : Vec k 4 →ₗ[k] Vec k 2 := LinearMap.pi ![linearFormEvaluation ha,linearFormEvaluation hb]
  have split (t : Vec k 4) : P t=![eval t a,eval t b] := by funext i;fin_cases i <;> rfl
  let Q : Fin 3 → Poly k 2 := ![C s*X 0^2,C s*X 0*X 1,C s*X 1^2]
  have image (i : Fin 3) : linearPullback P (Q i)=H i := by
    apply MvPolynomial.funext
    intro u
    rw [eval_linearPullback,split]
    change eval _ (Q i)=eval u ((Fintype.linearCombination k M.outputs ∘ c) i)
    fin_cases i <;> simp [Q,q0,q1,q2]
  have basis : LinearIndependent k Q := by
    apply LinearIndependent.of_comp (linearPullback P).toLinearMap
    exact (show (linearPullback P).toLinearMap ∘ Q=H from funext image).symm ▸ ind
  have pSur : Function.Surjective P := by
    by_contra bad
    obtain ⟨f,nf,kill⟩ := P.range.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr (fun ht ↦ bad (LinearMap.range_eq_top.mp ht)))
    let w₀ := f (Pi.single 0 1)
    let w₁ := f (Pi.single 1 1)
    have fval (v : Vec k 2) : f v=v 0*w₀+v 1*w₁ := by
      have vde : v=v 0 • Pi.single 0 1+v 1 • Pi.single 1 1 := by funext j;fin_cases j <;> simp
      calc f v = f (v 0 • Pi.single 0 1+v 1 • Pi.single 1 1) := congrArg f vde
           _ = _ := by simp only [map_add,map_smul,smul_eq_mul,w₀,w₁]
    have rel : Fintype.linearCombination k H ![w₀,w₁,0]=0 := by
      apply MvPolynomial.funext
      intro t
      have z : f (P t)=0 := kill (LinearMap.mem_range_self P t)
      rw [fval,split] at z
      change eval t (∑ i,(![w₀,w₁,0] i) • H i)=_
      simp [Fin.sum_univ_three,H,q0,q1,smul_eq_C_mul]
      change eval t a*w₀+eval t b*w₁=0 at z
      linear_combination s*eval t a*z
    have zero : (![w₀,w₁,0] : Vec k 3)=0 := ind.fintypeLinearCombination_injective (rel.trans (map_zero _).symm)
    apply nf
    apply LinearMap.ext
    intro v
    rw [fval,show w₀=0 from congrFun zero 0,show w₁=0 from congrFun zero 1,mul_zero,mul_zero,add_zero]
    rfl
  obtain ⟨R,inv⟩ := πw.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  let Cc := Fintype.linearCombination k c
  let j := R.comp ((LinearMap.inl k _ (Vec k 4)).comp Cc)
  have row (z : Vec k 3) : πw (j z)=(Cc z,0) := DFunLike.congr_fun inv _
  have ji : Function.Injective j := by
    intro x y h
    exact ci.fintypeLinearCombination_injective (congrArg Prod.fst ((row x).symm.trans ((congrArg πw h).trans (row y))))
  let space := j.range
  let e := LinearEquiv.ofInjective j ji
  let L := P.comp ((LinearMap.snd k _ _).comp πw)
  let D := (Fintype.linearCombination k Q).comp e.symm.toLinearMap
  have outside : Function.Surjective L := pSur.comp (Prod.snd_surjective.comp onto)
  have factor (v : Vec k 3) (x : Vec k 4) :
      dot (Cc v) (M.mapValue x)=eval (P x) (Fintype.linearCombination k Q v) := by
    have read (i : Fin 3) : dot (c i) (M.mapValue x)=eval (P x) (Q i) := by
      rw [←eval_linearPullback, image]
      simp [H,Fintype.linearCombination_apply,dot,NormalForms.mapValue,smul_eq_C_mul]
    change (Fintype.linearCombination k c v) ⬝ᵥ (M.mapValue x)=_
    simp only [Fintype.linearCombination_apply,sum_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_C_mul,map_sum,map_mul,eval_C]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (v i * ·) (read i)
  refine ⟨space,(LinearMap.finrank_range_of_inj ji).trans (finrank_fin_fun k),L,D,outside,?_,
    basis.fintypeLinearCombination_injective.comp e.symm.injective,?_,?_⟩
  · rintro _ ⟨z,rfl⟩
    change P (πw (j z)).2=0
    rw [row];exact map_zero P
  · intro u
    have hom (i : Fin 3) : (Q i).IsHomogeneous 2 := by
      fin_cases i <;> first | exact ((isHomogeneous_X k _).pow 2).C_mul s | exact (((isHomogeneous_X k _).C_mul s).mul (isHomogeneous_X k _))
    exact (homogeneousSubmodule (Fin 2) k 2).sum_mem fun i _ ↦ (homogeneousSubmodule (Fin 2) k 2).smul_mem _ (hom i)
  intro x u
  let v := e.symm u
  have uv : j v=u.val := congrArg Subtype.val (e.apply_symm_apply u)
  rw [←uv,eq,eq,map_add,row]
  change dot ((πw x).1+Cc v) (M.mapValue ((πw x).2+0))+eval ((πw x).2+0) M.residual=_
  rw [add_zero,show dot ((πw x).1+Cc v) (M.mapValue (πw x).2)=dot (πw x).1 (M.mapValue (πw x).2)+dot (Cc v) (M.mapValue (πw x).2) from add_dotProduct ..,factor]
  change _=dot (πw x).1 (M.mapValue (πw x).2)+eval (πw x).2 M.residual+
    eval (P (πw x).2) (Fintype.linearCombination k Q v)
  ring

end DimensionGrowth.BinaryOutputCoordinates
