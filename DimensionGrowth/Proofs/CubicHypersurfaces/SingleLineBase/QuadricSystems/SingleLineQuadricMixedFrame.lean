/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.QuadricSystems.SingleLineQuadricRulingProjection
public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.RankStrata.SingleLineRankTwoStandardFrame
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals
import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.BinaryMomentPolars
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreOutputDescent

/-! The last output on the single-line quadric cone is a nonzero mixed bilinear
form after subtracting a linear combination of the three square outputs. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.SingleLineOrdinaryRuling
variable {k : Type} [Field k]

private theorem completeQuotient {a b : ℕ} (P : Vec k (a+b) →ₗ[k] Vec k a)
    (sur : Function.Surjective P) :
    ∃ S : Vec k (a+b) ≃ₗ[k] (Vec k a × Vec k b),∀ t,(S t).1=P t := by
  obtain ⟨J,right⟩ := P.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
  have sec (x) : P (J x)=x := LinearMap.congr_fun right x
  have dim := P.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  let K : Vec k b ≃ₗ[k] P.ker := LinearEquiv.ofFinrankEq _ _ (by rw [finrank_fin_fun];omega)
  let L := J.coprod (P.ker.subtype.comp K.toLinearMap)
  have val (x : Vec k a) (y : Vec k b) : L (x,y)=J x+(K y).val := rfl
  have onto : Function.Surjective L := by
    intro v
    let u : P.ker := ⟨v-J (P v),by simp [LinearMap.mem_ker,sec]⟩
    exact ⟨(P v,K.symm u),by rw [val,K.apply_symm_apply];change J (P v)+(v-J (P v))=v;abel⟩
  let E := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [finrank_prod])).mpr onto,onto⟩
  refine ⟨E.symm,fun t ↦ ?_⟩
  obtain ⟨⟨x,y⟩,rfl⟩ := E.surjective t
  rw [E.symm_apply_apply]
  change x=P (J x+(K y).val)
  rw [map_add,sec,show P (K y).val=0 from (K y).property,add_zero]

structure MixedFrame (M : NormalForms k 4 4) where
  source : Vec k 4 ≃ₗ[k] (Vec k 2 × Vec k 2)
  output : Vec k 4 ≃ₗ[k] Vec k 4
  mixed : Vec k 2 →ₗ[k] Dual k (Vec k 2)
  nonzero : mixed≠0
  formula : ∀ t,let x := (source t).1; let z := (source t).2
    output (M.mapValue t)=![x 0^2,x 0*x 1,x 1^2,mixed x z]

theorem SquareProjection.mixedFrame [NeZero (2:k)] {M : NormalForms k 4 4} (B : SquareProjection M) :
    Nonempty (MixedFrame M) := by
  obtain ⟨S,first⟩ := completeQuotient (a:=2) (b:=2) B.P B.ontoP
  obtain ⟨O,three⟩ := completeQuotient (a:=3) (b:=1) B.R B.ontoR
  let h := ((LinearMap.proj (0:Fin 1)).comp (LinearMap.snd k (Vec k 3) (Vec k 1))).comp O.toLinearMap
  let c := (dotProductEquiv k (Fin 4)).symm h
  let Q := ∑ i,c i • M.outputs i
  have hom : Q.IsHomogeneous 2 := (homogeneousSubmodule (Fin 4) k 2).sum_mem fun i _ ↦
    (homogeneousSubmodule (Fin 4) k 2).smul_mem _ (M.quadratic i)
  have ev (x) : eval x Q=h (M.mapValue x) := by
    have dotEq := DFunLike.congr_fun ((dotProductEquiv k (Fin 4)).apply_symm_apply h) (M.mapValue x)
    exact (show eval x Q=dot c (M.mapValue x) by simp [Q,dot,smul_eq_C_mul,NormalForms.mapValue]).trans dotEq
  let J := S.symm.toLinearMap.comp (LinearMap.inl k (Vec k 2) (Vec k 2))
  let Z := S.symm.toLinearMap.comp (LinearMap.inr k (Vec k 2) (Vec k 2))
  let A := (quadricHessian k 4 Q).mulVecLin.comp Z
  let m := A.dualMap.comp ((dotProductEquiv k (Fin 4)).toLinearMap.comp J)
  have mixedVal (x z) : m x z=((quadricHessian k 4 Q)*ᵥ Z z) ⬝ᵥ J x := by
    change J x ⬝ᵥ (A z)=A z ⬝ᵥ J x
    exact dotProduct_comm ..
  have base (z) : eval (Z z) Q=0 := by
    rw [ev,B.base,map_zero]
    change B.P (Z z)=0
    rw [←first,show S (Z z)=(0,z) from S.apply_symm_apply _]
  let q := linearPullback J Q
  have qh : q.IsHomogeneous 2 := homogeneous_linearPullback J hom
  let w := dotProductEquiv k (Fin 3) ((binaryMomentRows (fun _ : Fin 1 ↦ q)).row 0)
  have pure (x) : eval (J x) Q=w (binarySquare x) :=
    (eval_linearPullback J x Q).symm.trans (binaryMomentRows_eval (fun _ : Fin 1 ↦ q) (fun _ ↦ qh) x 0)
  let last := h-w.comp B.R
  let L := LinearMap.pi (![ (LinearMap.proj (0:Fin 3)).comp B.R,
    (LinearMap.proj (1:Fin 3)).comp B.R,(LinearMap.proj (2:Fin 3)).comp B.R,last] : Fin 4 → Dual k (Vec k 4))
  have inj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    have rz : B.R v=0 := by funext i;fin_cases i <;> first | exact congrFun hv 0 | exact congrFun hv 1 | exact congrFun hv 2
    have z : h v-w (B.R v)=0 := congrFun hv 3
    rw [rz,map_zero,sub_zero] at z
    apply O.injective
    rw [map_zero]
    apply Prod.ext
    · exact (three v).trans rz
    · funext i;fin_cases i;exact z
  let E := LinearEquiv.ofBijective L ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp inj⟩
  have formula (t : Vec k 4) :
      E (M.mapValue t)=![(S t).1 0^2,(S t).1 0*(S t).1 1,(S t).1 1^2,m (S t).1 (S t).2] := by
    let x := (S t).1
    let z := (S t).2
    have split : J x+Z z=t := by
      change S.symm (x,0)+S.symm (0,z)=t
      rw [←map_add,show (x,0)+(0,z)=S t by simp [x,z],S.symm_apply_apply]
    have rr : B.R (M.mapValue t)=binarySquare x := (B.read t).trans (congrArg binarySquare (first t).symm)
    have rem : h (M.mapValue t)-w (B.R (M.mapValue t))=m x z := by
      rw [rr,←ev,←split,quadric_normalIncrement hom,pure,base,←mixedVal];abel
    funext i
    fin_cases i
    · exact congrFun rr 0
    · exact congrFun rr 1
    · exact congrFun rr 2
    · exact rem
  have nz : m≠0 := by
    intro zero
    let l := (LinearMap.proj (3:Fin 4)).comp E.toLinearMap
    have kill : Submodule.span k (Set.range M.mapValue)≤l.ker := Submodule.span_le.mpr (by
      rintro _ ⟨t,rfl⟩;change E (M.mapValue t) 3=0;rw [formula,zero];rfl)
    rw [normalQuadrics_spanValues] at kill
    have bad := kill (Submodule.mem_top (R:=k) (x:=E.symm (Pi.single 3 1)))
    change E (E.symm (Pi.single 3 1)) 3=0 at bad
    simp at bad
  exact ⟨S,E,m,nz,formula⟩

end DimensionGrowth.SingleLineOrdinaryRuling
