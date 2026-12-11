/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularSpaceNormalModel
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricSingular
import all DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldConeSingularLifts
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeHessianPairs
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineOppositeDisplacements
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricRanks
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiniteBase.FiniteBaseSmallImageRankTwo
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceRadicalPencil

/-! The inactive common radical gives a singular space of vector codimension
three, in the original ambient space. An active residual has full effective
dimension even when the quadratic outputs have a common radical. -/
public noncomputable section
open Module Matrix MvPolynomial
open scoped Classical
namespace DimensionGrowth.NormalForms
variable {k : Type} [Field k] {f n : ℕ}

/-- On common radical directions the gradient of the residual separates
the ternary reduction from the active quaternary models. -/
@[expose] def activeOnNormalRadical (M : NormalForms k 4 f) : Prop :=
  ∀ p,jacobian M.outputs p=0 → gradientAt M.residual p=0 → p=0

theorem inactiveNormalRadical_ternary [CharZero k] {F : Poly k n} (hom : F.IsHomogeneous 3)
    (M : NormalForms k 4 f) (model : M.hasModel F) (inactive : ¬M.activeOnNormalRadical) :
    ∃ f',∃ M' : NormalForms k 3 f',M'.hasModel F ∧ effective F≤f'+3 := by
  obtain ⟨p,jac,grad,np⟩ : ∃ p,jacobian M.outputs p=0 ∧ gradientAt M.residual p=0 ∧ p≠0 := by
    unfold activeOnNormalRadical at inactive
    push Not at inactive
    exact inactive
  obtain ⟨L,sur,val⟩ := model
  let N := (LinearMap.snd k (Vec k f) (Vec k 4)).comp L
  have onto : Function.Surjective N := fun z ↦ (sur (0,z)).imp fun _ eq ↦ congrArg Prod.snd eq
  let S := (k ∙ p).comap N
  have ker := N.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at ker
  have width := quotientComap_finrank N onto (k ∙ p)
  rw [finrank_span_singleton np] at width
  change 1+finrank k N.ker=finrank k S at width
  apply singularSpace_normalModel hom S (by omega)
  have van {d : ℕ} (P : Poly k 4) (PH : P.IsHomogeneous d)
      (pos : 0<d) (g : gradientAt P p=0) : eval p P=0 := by
    have euler : p ⬝ᵥ gradientAt P p=(d:k)*eval p P := by
      simpa only [gradientAt,dotProduct,map_sum,map_mul,eval_X,map_nsmul,nsmul_eq_mul,map_natCast] using
        congrArg (eval p) PH.sum_X_mul_pderiv
    rw [g,dotProduct_zero] at euler
    exact (mul_eq_zero.mp euler.symm).resolve_left (by exact_mod_cast pos.ne')
  have zero (i : Fin f) : gradientAt (M.outputs i) p=0 := congrFun jac i
  have base : M.mapValue p=0 := funext fun i ↦ van _ (M.quadratic i) (by decide) (zero i)
  intro x hx
  obtain ⟨a,eq⟩ := Submodule.mem_span_singleton.mp (show N x∈k ∙ p from hx)
  have normal : (L x).2=a • p := eq.symm
  have output : M.mapValue (L x).2=0 := by rw [normal,M.quadraticValue_scale,base,smul_zero]
  refine ⟨?_,fun j ↦ ?_⟩
  · rw [val]
    change dot (L x).1 (M.mapValue (L x).2)+eval (L x).2 M.residual=0
    rw [output,normal,M.cubic.eval_smul,van _ M.cubic (by decide) grad]
    simp [dot]
  have polarZero {d : ℕ} (P : Poly k 4) (PH : P.IsHomogeneous (d+1))
      (gp : gradientAt P p=0) (v : Vec k 4) : eval (a • p) (polar P v)=0 := by
    rw [eval_polar_eq_dot_gradient,show gradientAt P (a • p)=0 from funext fun i ↦ by
      change eval (a • p) (pderiv i P)=0
      rw [PH.pderiv.eval_smul,show eval p (pderiv i P)=0 from congrFun gp i,mul_zero]]
    exact dotProduct_zero _
  have row := normalModel_basePolar M L val x (Pi.single j 1) output
  simp only [normal,polarZero _ M.cubic grad,polarZero _ (M.quadratic _) (zero _),mul_zero,
    Finset.sum_const_zero,add_zero] at row
  simpa [polar,Pi.single_apply,ite_smul] using row

theorem activeNormalRadical_of_noTernary {K : Type} [Field K] [CharZero K] {F : Poly K n}
    (hom : F.IsHomogeneous 3) (high : 8≤effective F)
    (excluded : ¬withNormal F 3 (fun f _ ↦ 5≤f)) (M : NormalForms (Alg K) 4 f)
    (model : M.hasModel (geometric F)) : M.activeOnNormalRadical := by
  by_contra inactive
  obtain ⟨g,T,pres,rank⟩ := M.inactiveNormalRadical_ternary (hom.map _) model inactive
  rw [effective_baseChange] at rank
  exact excluded ⟨g,T,pres,by omega⟩

theorem activeNormalRadical_effective [IsAlgClosed k] [NeZero (2:k)] (M : NormalForms k 4 f)
    (active : M.activeOnNormalRadical) {F : Poly k (f+4)} (model : M.hasModel F)
    (hom : F.IsHomogeneous 3) : effective F=f+4 := by
  obtain ⟨L,sur,form⟩ := model
  have dims : finrank k (Vec k (f+4))=finrank k (Vec k f × Vec k 4) := by simp [finrank_prod]
  let e := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mpr sur,sur⟩
  have vertexEq : vertex F={0} := by
    apply M.vertex_eq_zero_of_normal L sur form e.injective
    intro h hv
    have ker : h∈(cubicHessianMap F).ker := (cubicHessianMap_ker hom).symm ▸ hv
    have H : hessian F h=0 := (cubicHessianMap_apply hom h).symm.trans ker
    have cross := normalModel_displacementCrossRank M F hom e form h
    rw [H,rank_zero] at cross
    let A := jacobian M.outputs (e h).2
    have small : finrank k A.mulVecLin.range=0 := (finrank_range_mulVecLin A).trans (by change 2*A.rank≤0 at cross;omega)
    have lin := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp small)
    have jac : A=0 := Matrix.mulVecLin_injective (by simpa using lin)
    have rad := cubicHessian_mul_self hom h
    rw [H,zero_mulVec] at rad
    have gh : gradientAt F h=0 := (smul_eq_zero.mp rad.symm).resolve_left (NeZero.ne _)
    have origin : gradientAt F (0 : Vec k (f+4))=0 := by simpa using cubicGradient_smul hom (0:k) (0 : Vec k (f+4))
    have grad := (M.splitGradient_eq e form h 0 (gh.trans origin.symm)).2
    have res : gradientAt M.residual (0 : Vec k 4)=0 := by simpa using cubicGradient_smul M.cubic (0:k) (0 : Vec k 4)
    apply active (e h).2 jac
    simpa only [e.map_zero,Prod.fst_zero,Prod.snd_zero,mulVec_zero,res,zero_add,
      show jacobian M.outputs (e h).2=0 from jac,transpose_zero,zero_mulVec] using grad
  obtain ⟨same,total⟩ := vertex_kernel_rank F
  have trivial : (Fintype.linearCombination k (fun i ↦ pderiv i F)).ker=⊥ :=
    SetLike.coe_injective (same.symm.trans vertexEq)
  rwa [trivial,finrank_bot,add_zero] at total

end DimensionGrowth.NormalForms
