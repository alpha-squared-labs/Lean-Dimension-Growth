/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagBlockFrame
public import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineSquareFlagDescent
import all DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankNine.BinaryOutputs.NineSquareNormalCoordinates
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator

/-! Choose the binary square coordinate of a descended flag while
preserving both its first normal coordinate and the polar of every
tangent radical vector. This change does not require the tangent
matrix to be invertible. -/

public noncomputable section
open Matrix Module MvPolynomial
namespace DimensionGrowth
variable {k : Type} [Field k] [NeZero (2:k)] [NeZero (3:k)] {R : ℕ}

theorem normalFlag_singleSquareBlock {F : Poly k 9} (hom : F.IsHomogeneous 3)
    {A S H : Submodule k (Vec k 9)} (flag : normalFlag F A S H R) (width : finrank k S=6)
    (sq : nonzeroSquareOutput F S H) :
    ∃ (E : Vec k 9 ≃ₗ[k] (Vec k 6 × Vec k 3)) (M : Mat k 6) (B : Fin 6 → Poly k 3) (c : Poly k 3) (e : Vec k 6),
      M.IsSymm ∧ M.rank=R ∧ (∀ i,(B i).IsHomogeneous 2) ∧ (∀ v,v∈S ↔ (E v).2=0) ∧
      (∀ v,v∈H ↔ (E v).2 0=0) ∧ (∀ x t,eval (E.symm (x,t)) F=quadricZeroCentreModel M B (fun z ↦ eval z c) x t) ∧
      (∀ z w : k,quadricZeroCentreOutputs B ![0,z,w]=z^2 • e) ∧
      (∀ x t,eval (E.symm (0,t)) (polar F (E.symm (x,0)))=x ⬝ᵥ quadricZeroCentreOutputs B t) ∧
      ∀ a,M*ᵥa=0 → ∀ v∈S,hessian F (E.symm (a,0))*ᵥv=0 := by
  classical
  obtain ⟨p,ph,f,fp,square,d,ds,act⟩ := sq
  obtain ⟨E,M,B,c,sym,rk,bh,_,span,hyper,model,output,kill⟩ := normalFlag_quadricBlockFrame_radical hom flag width
  let J := E.symm.toLinearMap.comp (LinearMap.inl k (Vec k 6) (Vec k 3))
  let K := E.symm.toLinearMap.comp ((LinearMap.inr k (Vec k 6) (Vec k 3)).comp flagTailLift)
  have js (x) : J x∈S := (span _).mpr (by simp [J])
  have kh (z : Vec k 2) : K z∈H := (hyper _).mpr (by simp [K,flagTailLift])
  have vanish (s) (hs : s∈S) : f s=0 :=
    (pow_eq_zero_iff (by decide : 2≠0)).mp ((mul_eq_zero.mp ((square d ds s (flag.2.1 hs)).symm.trans
      (normalFlag_sectionTangents flag hs (flag.2.1 ds)))).resolve_right act)
  let g := f.comp K
  have decomp : J (E p).1+K (Fin.tail (E p).2)=p := by
    apply E.injective
    have tail : flagTailLift (Fin.tail (E p).2)=(E p).2 := by
      funext i;cases i using Fin.cases with
      | zero => exact ((hyper p).mp ph).symm
      | succ i => rfl
    simp [J,K,tail]
  have ng : g≠0 := by
    intro h
    have q := congrArg f decomp
    rw [map_add,vanish _ (js _),show f (K (Fin.tail (E p).2))=0 from DFunLike.congr_fun h _,fp,zero_add] at q
    exact zero_ne_one q
  obtain ⟨W,wy,wz⟩ := squareNormalChange g ng
  let D := (LinearEquiv.refl k (Vec k 6)).prodCongr W.symm
  let T := E.trans D
  let Q (i : Fin 6) := linearPullback W.toLinearMap (B i)
  let c₀ := linearPullback W.toLinearMap c
  have values (t : Vec k 3) : quadricZeroCentreOutputs Q t=quadricZeroCentreOutputs B (W t) :=
    funext fun i ↦ eval_linearPullback W.toLinearMap t (B i)
  have frame (x : Vec k 6) (t : Vec k 3) : T.symm (x,t)=E.symm (x,W t) := rfl
  have tan (x : Vec k 6) : T.symm (x,0)=E.symm (x,0) := by rw [frame,map_zero]
  let e := (dotProductEquiv k (Fin 6)).symm ((dotProductEquiv k (Fin 9) (gradientAt F p)).comp J)
  have ex (x : Vec k 6) : e ⬝ᵥ x=eval p (polar F (J x)) := by
    rw [eval_polar_eq_dot_gradient]
    change e ⬝ᵥ x=J x ⬝ᵥ gradientAt F p
    rw [dotProduct_comm (J x)]
    exact DFunLike.congr_fun ((dotProductEquiv k (Fin 6)).apply_symm_apply _) x
  refine ⟨T,M,Q,c₀,e,sym,rk,fun i ↦ homogeneous_linearPullback _ (bh i),?_,?_,?_,?_,?_,?_⟩
  · intro v
    change v∈S ↔ W.symm (E v).2=0
    rw [span,LinearEquiv.map_eq_zero_iff]
  · intro v
    change v∈H ↔ W.symm (E v).2 0=0
    rw [←wy (W.symm (E v).2),W.apply_symm_apply,hyper]
  · intro x t
    rw [frame,model,quadricZeroCentreModel,quadricZeroCentreModel,wy,values,eval_linearPullback]
    rfl
  · intro z w
    let t : Vec k 3 := ![0,z,w]
    have tail : flagTailLift (Fin.tail (W t))=W t := by
      funext j;cases j using Fin.cases with
      | zero => exact (wy t).symm
      | succ j => rfl
    have sub : K (Fin.tail (W t))=E.symm (0,W t) := by
      change E.symm (0,flagTailLift (Fin.tail (W t)))=_
      rw [tail]
    have bil (x : Vec k 6) : x ⬝ᵥ quadricZeroCentreOutputs B (W t)=z^2*(e ⬝ᵥ x) := by
      rw [←output,←sub,ex]
      exact (square (J x) (js x) (K (Fin.tail (W t))) (kh _)).trans (by rw [show f (K (Fin.tail (W t)))=z from wz t])
    rw [values]
    funext i
    simpa [dotProduct_single,single_dotProduct] using bil (Pi.single i 1)
  · intro x t
    rw [frame,tan,values,output]
  · intro a ha v hv
    rw [tan]
    exact kill a ha v hv

end DimensionGrowth
