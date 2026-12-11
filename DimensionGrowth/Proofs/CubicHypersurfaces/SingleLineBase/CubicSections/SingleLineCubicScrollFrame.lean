/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineSurfaceSquareHeightRemaining
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.QuadricSystems.SingleLineQuadricMixedFrame
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreOutputDescent
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals
public import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.BinaryMomentPolars
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineTenFreePolarCover
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldNormalPlaneImage

/-! The cubic surface image of the single-line count with surface image in binary ruling coordinates.
The base differential supplies the two mixed outputs. The base-point condition
is exactly the exclusion of the projection centre from the cubic scroll. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.SingleLineCubicScroll
variable {k : Type} [Field k]

def binaryPart (t : Vec k 4) : Vec k 2 := ![t 1,t 2]

structure Frame (M : NormalForms k 4 4) where
  source : Vec k 4 ≃ₗ[k] Vec k 4
  output : Vec k 4 ≃ₗ[k] (Vec k 2 × Vec k 2)
  q : Vec k 3 →ₗ[k] Vec k 2
  h : Vec k 3 →ₗ[k] Vec k 2
  ontoQ : Function.Surjective q
  outside : ∀ x : Vec k 2,x≠0 → q (binaryMomentValue x)=0 → h (binaryMomentValue x)∉k ∙ x
  values : ∀ t,let p := source t;let x := binaryPart p
    output (M.mapValue t)=(q (binaryMomentValue x),h (binaryMomentValue x)+p 3 • x)

private theorem completeInjection (D : Vec k 2 →ₗ[k] Vec k 4) (inj : Function.Injective D) :
    ∃ S : Vec k 4 ≃ₗ[k] (Vec k 2 × Vec k 2),∀ x,S (D x)=(0,x) := by
  obtain ⟨J,left⟩ := D.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have sec (x) : J (D x)=x := LinearMap.congr_fun left x
  have sur : Function.Surjective J := fun x ↦ ⟨D x,sec x⟩
  have dim := J.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  let W : Vec k 2 ≃ₗ[k] J.ker := LinearEquiv.ofFinrankEq _ _ (by rw [finrank_fin_fun];omega)
  let L := (J.ker.subtype.comp W.toLinearMap).coprod D
  have onto : Function.Surjective L := by
    intro y
    let u : J.ker := ⟨y-D (J y),by simp [LinearMap.mem_ker,sec]⟩
    refine ⟨(W.symm u,J y),?_⟩
    change (W (W.symm u)).val+D (J y)=y
    rw [W.apply_symm_apply];exact sub_add_cancel .. 
  let E := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [finrank_prod])).mpr onto,onto⟩
  refine ⟨E.symm,fun x ↦ E.symm_apply_eq.mpr ?_⟩
  change D x=(W 0).val+D x
  simp

theorem frame_of_ternary [NeZero (2:k)] (M : NormalForms k 4 4) (e : Vec k 4 ≃ₗ[k] Vec k 4)
    (Q : Fin 4 → Poly k 3) (quad : ∀ i,(Q i).IsHomogeneous 2)
    (read : ∀ z i,M.mapValue z i=eval (Fin.tail (e z)) (Q i))
    (base : ∀ y,(∀ i,eval y (Q i)=0) ↔ y 0=0 ∧ y 1=0)
    (rank : (jacobian Q (Pi.single 2 1)).rank=2) : Nonempty (Frame M) := by
  let p : Vec k 3 := Pi.single 2 1
  let J := LinearMap.pi (![LinearMap.proj (0:Fin 2),LinearMap.proj 1,0] : Fin 3 → Dual k (Vec k 2))
  let A := (jacobian Q p).mulVecLin
  let D := A.comp J
  have zero (i) : eval p (Q i)=0 := (base p).mpr (by simp [p]) i
  have grad (i) : quadricHessian k 3 (Q i)*ᵥ p=(jacobian Q p) i := quadricHessianEval_gradient (quad i) p
  have kernel : A p=0 := by
    funext i
    have diag := (quadricHessian_spec (quad i)).2.2 p
    change p ⬝ᵥ quadricHessian k 3 (Q i)*ᵥ p=_ at diag
    rw [grad,zero,mul_zero,dotProduct_comm] at diag
    exact diag
  have decomp (v : Vec k 3) : v=J ![v 0,v 1]+v 2 • p := by funext i;fin_cases i <;> simp [J,p]
  have same : A.range=D.range := by
    apply le_antisymm _ (LinearMap.range_comp_le_range ..)
    rintro _ ⟨y,rfl⟩
    refine ⟨![y 0,y 1],?_⟩
    conv_rhs => rw [decomp y,map_add,map_smul,kernel,smul_zero,add_zero]
    rfl
  have dimD := D.finrank_range_add_finrank_ker
  rw [←same,finrank_range_mulVecLin,rank,finrank_fin_fun] at dimD
  have inj : Function.Injective D := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))
  obtain ⟨O,adapt⟩ := completeInjection D inj
  let P (i : Fin 4) := linearPullback J (Q i)
  let W := (binaryMomentRows P).mulVecLin
  have pure (x i) : eval (J x) (Q i)=W (binaryMomentValue x) i :=
    (eval_linearPullback J x _).symm.trans (binaryMomentRows_eval P (fun j ↦ homogeneous_linearPullback J (quad j)) x i)
  let q := (LinearMap.fst k (Vec k 2) (Vec k 2)).comp (O.toLinearMap.comp W)
  let h := (LinearMap.snd k (Vec k 2) (Vec k 2)).comp (O.toLinearMap.comp W)
  have form (x : Vec k 2) (z : k) : O (fun i ↦ eval (J x+z • p) (Q i))=
      (q (binaryMomentValue x),h (binaryMomentValue x)+z • x) := by
    have out : (fun i ↦ eval (J x+z • p) (Q i))=W (binaryMomentValue x)+z • D x := by
      funext i
      rw [quadric_normalIncrement (quad i),mulVec_smul,smul_dotProduct,grad,
        (quad i).eval_smul,zero,mul_zero,add_zero,pure]
      rfl
    rw [out,map_add,map_smul,adapt]
    exact Prod.ext (by simp [q]) rfl
  have values (t : Vec k 4) :
      O (M.mapValue t)=(q (binaryMomentValue (binaryPart (e t))),
        h (binaryMomentValue (binaryPart (e t)))+(e t) 3 • binaryPart (e t)) := by
    rw [funext (read t)]
    conv_lhs => rw [decomp (Fin.tail (e t))]
    exact form _ _
  have onto : Function.Surjective q := by
    let f := (LinearMap.fst k (Vec k 2) (Vec k 2)).comp O.toLinearMap
    have cover : Submodule.span k (Set.range M.mapValue)≤q.range.comap f :=
      Submodule.span_le.mpr (by rintro _ ⟨t,rfl⟩;exact ⟨_,(congrArg Prod.fst (values t)).symm⟩)
    rw [normalQuadrics_spanValues] at cover
    intro x
    have z := cover (Submodule.mem_top (R:=k) (x:=O.symm (x,0)))
    change (O (O.symm (x,0))).1∈q.range at z
    rwa [O.apply_symm_apply] at z
  refine ⟨e,O,q,h,onto,fun x nx van contained ↦ ?_,values⟩
  obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp contained
  have atZ := form x (-s)
  rw [van,←hs,show s • x+(-s) • x=0 by rw [neg_smul,add_neg_cancel]] at atZ
  have eq : (fun i ↦ eval (J x+(-s) • p) (Q i))=0 := O.injective (atZ.trans (map_zero O).symm)
  have coords := (base _).mp (fun i ↦ congrFun eq i)
  apply nx;funext i;fin_cases i <;> first | simpa [J,p] using coords.1 | simpa [J,p] using coords.2

/-- The original cubic-image condition alone supplies the binary frame and the
exterior-centre test, on the given normal presentation. -/
theorem frame_of_cubicImage [NeZero (2:k)] (M : NormalForms k 4 4) (shape : M.singleLineCubicImage) :
    Nonempty (Frame M) := by
  obtain ⟨⟨_,d,P,hom,irr,ideal,branch⟩,R,cubic,ir,eq⟩ := shape
  rcases branch with ⟨rfl,_⟩|⟨_,e,Q,_,quad,read,base,rank⟩
  · have mem : P∈Ideal.span {R} := eq ▸ ideal.symm ▸ Ideal.subset_span (Set.mem_singleton _)
    have le := totalDegree_le_of_dvd_of_isDomain (Ideal.mem_span_singleton.mp mem) irr.ne_zero
    rw [cubic.totalDegree ir.ne_zero,hom.totalDegree irr.ne_zero] at le
    omega
  · exact frame_of_ternary M e Q quad read base rank

end DimensionGrowth.SingleLineCubicScroll
