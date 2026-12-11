/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryExceptionalNonconstant
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernarySmallSpan
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryExceptionalNonconstant
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.RankStrata.FiveTernaryExceptionalSpan
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernarySmallSpan
import all DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryEndpointCodimension

/-! The pole on the nonproportional rank-one chart in the original
normal coordinates. A nonzero value of the residual cubic on the
omitted axis suffices, without a shear or a change of frequencies. -/
public noncomputable section
open MvPolynomial Matrix
namespace DimensionGrowth

variable {k : Type} [Field k] [IsAlgClosed k] [NeZero (2:k)]

/-- On every surface component, for all original twists, a residual
cubic nonzero on the projection centre prevents a constant phase.
The normal and output frames may be chosen geometrically. -/
theorem fiveTernary_exceptionalComponent_nonconstant_in_frame (M : NormalForms k 3 5)
    (S : Vec k 3 ≃ₗ[k] Vec k 3) (A : Vec k 5 ≃ₗ[k] Vec k 5)
    (frame : ∀ x,A (M.mapValue x)=ternarySquareCentreMap (S x))
    (G : Poly k 3) (hom : G.IsHomogeneous 3) (nz : eval (S.symm ![0,0,1]) G≠0)
    (p : Vec k 3) (v : Vec k 5) (P : S p 0≠0 ∨ S p 1≠0)
    (μ δ : k) (nd : δ≠0) (ruled : A v=squareCentreFrequency (S p) μ δ)
    (w : Vec k (5+3)) (C₀ : Set (Vec k (3+2)))
    (dim : affineDim (twoEndpointFiber M p v)=2) (top : topComponent (twoEndpointFiber M p v) C₀ 2) :
    w ∉ constantPhaseFrequencies (fun z ↦ back z 0*eval (front z) G+back z 1*eval (front z+p) G)
      (fiveTernaryEndpointOutput M p) C₀ := by
  intro constant
  let Q := ternarySquareCentreNormalForms k
  have model (x) : A (M.mapValue x)=Q.mapValue (S x) := (frame x).trans (ternarySquareCentreNormalForms_value _).symm
  let E := endpointBlocks S (LinearEquiv.refl k (Vec k 2))
  have domain : E '' twoEndpointFiber M p v=twoEndpointFiber Q (S p) (A v) := by
    have member (x) : E x∈twoEndpointFiber Q (S p) (A v) ↔ x∈twoEndpointFiber M p v := by
      simp only [twoEndpointFiber,Set.mem_ofPred_eq,E,blocks_front,blocks_back,LinearEquiv.refl_apply,
        ←map_add S,←model,←map_smul A,←map_add A,←map_neg A,A.map_ne_zero_iff,A.injective.eq_iff]
    ext y
    obtain ⟨x,rfl⟩ := E.surjective y
    exact ⟨fun ⟨a,ha,eq⟩ ↦ (member x).mpr (E.injective eq ▸ ha),fun h ↦ ⟨x,(member x).mp h,rfl⟩⟩
  have component := topComponent_linearImage top E
  rw [domain,ruled] at component
  have dim' := (fiveTernary_twoEndpoint_changeCoordinates M Q S A model p v).symm.trans dim
  rw [ruled] at dim'
  obtain ⟨z₀,initial⟩ : C₀.Nonempty := by
    by_contra! empty
    have prime := top.2.1
    rw [empty,vanishingIdeal_empty] at prime
    exact prime.ne_top rfl
  let e := S.symm ![0,0,1]
  let u (s y : k) := s • p+y • e
  let c := front (m:=5) w
  let l := back (m:=5) w
  let t := back z₀ 0*eval (front z₀) G+back z₀ 1*eval (front z₀+p) G+dot w (fiveTernaryEndpointOutput M p z₀)
  let U (i : Fin 3) : Poly k 2 := X 0*C (p i)+X 1*C (e i)
  let V (i : Fin 3) : Poly k 2 := U i+C (p i)
  let F (x : k) (y : k) := u x y+p
  let L : Poly k 2 := ∑ i, C (l i)*U i
  let O : Poly k 2 := ∑ i, C (c i)*aeval V (M.outputs i)
  let b : Poly k 2 := C μ*X 1-(X 0+1)*C δ
  let r : Poly k 2 := -C μ*X 1+X 0*C δ
  let N : Poly k 2 := b*(X 0+1)*aeval U G+r*X 0*(aeval V G+O)+(L-C t)*X 1*X 0*(X 0+1)
  have Uv (s y : k) : (fun i ↦ eval ![s,y] (U i))=u s y := by
    funext i;simp [U,u,Pi.smul_apply,smul_eq_mul]
  have Vv (s y : k) : (fun i ↦ eval ![s,y] (V i))=u s y+p := by
    funext i;exact (map_add _ _ _).trans (congrArg₂ (·+·) (congrFun (Uv s y) i) (eval_C _))
  have substP (W : Fin 3 → Poly k 2) (h : Poly k 3) (s y : k) :
      eval ![s,y] (aeval W h)=eval (fun i ↦ eval ![s,y] (W i)) h := by
    change aeval (R:=k) ![s,y] (aeval W h)=_
    rw [comp_aeval_apply,aeval_eq_eval]
    rfl
  have val (s y : k) : eval ![s,y] N=
      (μ*y-(s+1)*δ)*(s+1)*eval (u s y) G+(-μ*y+s*δ)*s*(eval (F s y) G+dot c (M.mapValue (F s y)))+
        (dot l (u s y)-t)*y*s*(s+1) := by
    simp only [N,b,r,L,O,map_add,map_mul,map_sub,map_neg,map_one,map_sum,eval_C,eval_X,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_fin_one,substP,Uv,Vv]
    change _+(_-t)*y*s*(s+1)=_
    simp only [dot,NormalForms.mapValue,F]
    rw [show (∑ i,l i*eval ![s,y] (U i))=∑ i,l i*(u s y i) from
      Finset.sum_congr rfl (fun i _ ↦ congrArg (l i*·) (congrFun (Uv s y) i))]
  have zero : N=0 := by
    apply squareCentre_component_identity Q ternarySquareCentreNormalForms_value (S p) P μ δ nd (E '' C₀) dim' component N
    rintro s y op ⟨x,hx,coord⟩
    have aligned : S (u s y)=squareCentreEndpointPoint (S p) s y := by
      rw [show S (u s y)=s • S p+y • ![0,0,1] by simp [u,e]]
      funext i;fin_cases i <;> simp [squareCentreEndpointPoint,Pi.smul_apply,smul_eq_mul]; ring
    have fr : front x=u s y := by
      apply S.injective
      rw [aligned,←blocks_front S (LinearEquiv.refl k (Vec k 2)) x]
      change front (n:=2) (E x)=_
      rw [coord]
      exact funext (Fin.append_left _ _)
    have ba : back x=![squareCentreLeftScalar μ δ s y,squareCentreRightScalar μ δ s y] := by
      have eq := congrArg (back (m:=3) (n:=2)) coord
      rw [show back (E x)=back x from blocks_back S (LinearEquiv.refl k (Vec k 2)) x] at eq
      exact eq.trans (funext (Fin.append_right _ _))
    have con := constant x hx z₀ initial
    change back x 0*eval (front x) G+back x 1*eval (front x+p) G+dot w (fiveTernaryEndpointOutput M p x)=t at con
    rw [endpointOutput_pairing,fr,ba] at con
    change squareCentreLeftScalar μ δ s y*eval (u s y) G+squareCentreRightScalar μ δ s y*eval (F s y) G+
      (squareCentreRightScalar μ δ s y*dot c (M.mapValue (F s y))+dot l (u s y))=t at con
    unfold squareCentreLeftScalar squareCentreRightScalar at con
    field_simp [op.1,op.2.1,op.2.2.1] at con
    rw [val]
    linear_combination con
  have slope (y : k) (ny : y≠0) : μ*y-δ=0 := by
    have pole := (val 0 y).symm.trans (by rw [zero,map_zero])
    simp only [u,zero_smul,zero_add,mul_zero,zero_mul,mul_one,one_mul,add_zero,hom.eval_smul] at pole
    exact (mul_eq_zero.mp pole).resolve_right (mul_ne_zero (pow_ne_zero 3 ny) nz)
  exact nd ((mul_eq_zero.mp (show (2:k)*δ=0 by
    linear_combination -(slope 1 one_ne_zero)-(slope (-1) (neg_ne_zero.mpr one_ne_zero)))).resolve_left (NeZero.ne _))

end DimensionGrowth
