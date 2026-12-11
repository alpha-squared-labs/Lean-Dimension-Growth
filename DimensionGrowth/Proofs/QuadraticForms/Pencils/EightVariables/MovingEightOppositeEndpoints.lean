/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightOppositeOriginal
import all DimensionGrowth.Proofs.QuadraticForms.Pencils.EightVariables.MovingEightOppositeOriginal
import DimensionGrowth.Proofs.ExponentialSums.QuadraticPhases.OppositeScalars.OppositeRankStrata
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseTwistSupports
import DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricShiftHyperplanes
import Mathlib.Algebra.MvPolynomial.Funext

/-! All affine endpoint hyperplanes share one geometric exceptional
displacement set. Its equations are the cubic Hessian minors, so the
direction and the translate of a hyperplane may both vary with the shift. -/

@[expose] public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth.MovingEightOpposite
variable {k : Type} [Field k] {n : ℕ}

/-- A cubic translation difference constant on any affine hyperplane has
quadratic rank at most two. The ground field may be finite. -/
theorem affine_translation_rank [NeZero (2:k)] [NeZero (3:k)] {F : Poly k n} (hom : F.IsHomogeneous 3)
    (J : Submodule k (Vec k n)) (dim : finrank k J+1=n) (u h : Vec k n) (c : k)
    (shift : ∀ x∈J, eval (u+x+h) F-eval (u+x) F=c) : (hessian F h).rank≤2 := by
  let M := hessian F h
  let t := (2:k)⁻¹ • h
  let v := u+t
  have double : t+t=h := by
    change (2:k)⁻¹ • h+(2:k)⁻¹ • h=h
    rw [←add_smul,←two_mul,mul_inv_cancel₀ (NeZero.ne (2:k)),one_smul]
  have constant (x) (hx : x∈J) : (2:k)⁻¹*quad M (v+x)+eval h F/4=c := by
    have base := oppositeCubic_midpoint hom h (v+x)
    change eval (v+x+t) F-eval (v+x-t) F=_ at base
    rw [show v+x+t=u+x+h from (by dsimp [v]; rw [←double]; abel),
      show v+x-t=u+x from (by dsimp [v]; abel),shift x hx] at base
    exact base.symm
  have iso (x) (hx : x∈J) (y) (hy : y∈J) : y ⬝ᵥ M *ᵥ x=0 := by
    have mix := constant (x+y) (J.add_mem hx hy)
    have left := constant x hx
    have right := constant y hy
    have center := constant 0 J.zero_mem
    have sym : x ⬝ᵥ M *ᵥ y=y ⬝ᵥ M *ᵥ x := (hessian_isSymm F h).dotProduct_mulVec_comm ..
    have gram (w : Vec k n) : quad M w=w ⬝ᵥ M *ᵥ w := rfl
    simp only [add_zero,gram,mulVec_add,add_dotProduct,dotProduct_add,sym] at mix left right center
    have eq : (2:k)⁻¹*(2*(y ⬝ᵥ M *ᵥ x))=0 := by linear_combination mix-left-right+center
    rwa [←mul_assoc,inv_mul_cancel₀ (NeZero.ne (2:k)),one_mul] at eq
  have rad : restrictedMatrixRadical M ⊤=M.mulVecLin.ker := by
    ext x
    rw [mem_restrictedMatrixRadical]
    simp only [Submodule.mem_top,true_and,forall_const,LinearMap.mem_ker,Matrix.mulVecLin_apply]
    refine ⟨fun all ↦ funext fun i ↦ ?_,fun z _ ↦ by simp [z,dot]⟩
    simpa [dot,Pi.single_apply,dotProduct] using all (Pi.single i 1)
  have bound := restrictedMatrix_isotropicDimension M J ⊤ le_top iso
  rw [rad,finrank_top,finrank_fin_fun] at bound
  have dims := M.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_fin_fun] at dims
  change finrank k J+finrank k J≤n+finrank k M.mulVecLin.ker at bound
  change M.rank+finrank k M.mulVecLin.ker=n at dims
  change M.rank≤2
  omega

/-- All rank-at-most-two geometric displacements in a moving presentation
have codimension at least five, with any number of original vertex variables. -/
theorem original_low_codim [IsAlgClosed k] [NeZero (2:k)] {F : Poly k n}
    (hom : F.IsHomogeneous 3) (moving : movingEight F) : codimAtLeast {h | (hessian F h).rank≤2} 5 := by
  obtain ⟨P,b,H,hb,hH,nH,reg,all,R,onto,vals⟩ := moving
  have sur : Function.Surjective (grouped (k:=k)) := by
    rintro ⟨⟨t,d⟩,⟨⟨a,w⟩,c⟩⟩
    refine ⟨![a 0,a 1,c,t 0,t 1,w,d 0,d 1],?_⟩
    ext i <;> first | fin_cases i <;> rfl | rfl
  have size : finrank k (Vec k 8)=finrank k (Source k) := by simp [Source,finrank_prod]
  let C := LinearEquiv.ofBijective (grouped (k:=k)) ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank size).mpr sur,sur⟩
  let L := C.symm.toLinearMap.comp R
  have ontoL : Function.Surjective L := C.symm.surjective.comp onto
  obtain ⟨J,sectionEq⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr ontoL)
  let G := linearPullback J F
  have split (x) : L (J x)=x := LinearMap.congr_fun sectionEq x
  have same (x) : R (J (L x))=R x := C.symm.injective (split (L x))
  have eq : F=linearPullback L G := by
    apply MvPolynomial.funext
    intro x
    rw [eval_linearPullback,show eval (L x) G=eval (J (L x)) F from eval_linearPullback ..,vals,vals,same]
  have gh := homogeneous_linearPullback J hom
  have model : movingEight F := ⟨P,b,H,hb,hH,nH,reg,all,R,onto,vals⟩
  obtain ⟨e,P',b',H',reg',all',hb',_,_,form⟩ := model_quotient_frame L eq gh model
  let W := linearPullback e.toLinearMap G
  have normalized (a : Vec k 3) (y : Vec k 5) : eval (Fin.append a y) W=
      dot a (MovingEightPair.output b' H' y)+MovingEightPair.remainder P' y := (eval_linearPullback ..).trans (form a y)
  have cap := rank_two_codim (homogeneous_linearPullback e.toLinearMap gh) P' reg' all' b' hb' H' normalized
  let Q := e.symm.toLinearMap.comp L
  have out := codimAtLeast_surjectivePreimage Q (e.symm.surjective.comp ontoL) cap
  have test (h) : (hessian W (Q h)).rank=(hessian F h).rank := by
    change (hessian (linearPullback e.toLinearMap G) (e.symm (L h))).rank=_
    rw [cubicHessian_rank_surjectivePullback _ e.surjective gh,LinearEquiv.coe_toLinearMap,e.apply_symm_apply]
    exact (cubicHessian_rank_surjectivePullback L ontoL gh h).symm.trans (congrArg (fun Z ↦ (hessian Z h).rank) eq.symm)
  change codimAtLeast {h | (hessian W (Q h)).rank≤2} 5 at out
  simpa only [test] using out

/-- The same bounded-complexity set controls every affine endpoint,
including all translates, and has geometric codimension at least five. -/
theorem shared_endpoint_support (n : ℕ) : ∃ B : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k] [NeZero (2:k)] [NeZero (3:k)]
    (F : Poly k n), F.IsHomogeneous 3 → movingEight F →
    let S := {h | (hessian F h).rank≤2}
    complexity S B ∧ codimAtLeast S 5 ∧ ∀ (J : Submodule k (Vec k n)), finrank k J+1=n →
      ∀ (u h : Vec k n) (c : k), (∀ x∈J,eval (u+x+h) F-eval (u+x) F=c) → h∈S := by
  obtain ⟨B,bound⟩ := hessianRankLt_complexity n 3
  refine ⟨B,?_⟩
  intro k _ _ _ _ F hom moving S
  exact ⟨by simpa only [S,Nat.lt_succ_iff] using bound k F hom,original_low_codim hom moving,
    fun J dim u h c const ↦ affine_translation_rank hom J dim u h c const⟩

end DimensionGrowth.MovingEightOpposite
