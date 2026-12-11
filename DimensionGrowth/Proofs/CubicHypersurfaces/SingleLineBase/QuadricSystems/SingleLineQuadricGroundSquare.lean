/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.QuadricSystems.SingleLineQuadricSquareDescent
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.SectionPolarTests
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import Mathlib.Algebra.MvPolynomial.Funext

/-! Original-number-field binary square coordinates from the intrinsic
geometric pair. The binary coefficients are obtained by evaluating the
original polars on an original linear section of the normal quotient. -/
@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.BinaryOutputCoordinates
variable {k : Type} [Field k] [CharZero k] {n : ℕ}

/-- The translating space and the entire binary polynomial system descend
together. In particular the residual cubic may have arbitrary coefficients. -/
theorem squareFrame_ground {F : Poly k n} {U : Submodule (Alg k) (Vec (Alg k) n)}
    (M : SquareFrame (geometric F) U) (hom : F.IsHomogeneous 3) (eff : effective F=n)
    (sing : affineDim (singularCone (geometric F))≤4) (three : finrank (Alg k) U=3) :
    squareSpace F (planeFieldPoints k U) := by
  let U₀ := planeFieldPoints k U
  let W := planeFieldPoints k M.L.ker
  let ι := algebraMap k (Alg k)
  let lift (x : Vec k n) := extendVec ι x
  obtain ⟨hU,hW⟩ := squareFrame_descends M hom eff sing three
  have width := M.L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr M.onto,finrank_top,finrank_fin_fun,finrank_fin_fun,←hW,baseSpace_finrank] at width
  have dim := W.finrank_quotient_add_finrank
  rw [finrank_fin_fun] at dim
  have two : finrank k (Vec k n ⧸ W)=2 := by change 2+finrank k W=n at width;omega
  let b := (finBasisOfFinrankEq k (Vec k n ⧸ W) two).equivFun
  let P := b.toLinearMap.comp W.mkQ
  have pSur : Function.Surjective P := b.surjective.comp W.mkQ_surjective
  have kp (x : Vec k n) : P x=0 ↔ x∈W := (b.map_eq_zero_iff).trans (Submodule.Quotient.mk_eq_zero W)
  obtain ⟨R,right⟩ := P.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr pSur)
  have inverse (y) : P (R y)=y := DFunLike.congr_fun right y
  have residual (x : Vec k n) : M.L (lift x)=M.L (lift (R (P x))) := by
    have k0 : x-R (P x)∈W := (kp _).mp (by rw [map_sub,inverse,sub_self])
    have sub : lift (x-R (P x))=lift x-lift (R (P x)) := funext fun i ↦ map_sub ι _ _
    change M.L (lift (x-R (P x)))=0 at k0
    rwa [sub,map_sub,sub_eq_zero] at k0
  let A := Fintype.linearCombination k (fun i ↦ pderiv i F)
  let D := (linearPullback R).toLinearMap.comp (A.comp U₀.subtype)
  let inc (u : U₀) : U := ⟨lift u.val,u.property⟩
  have original (x : Vec k n) (u : U₀) :
      ι (eval x (polar F u.val))=eval (M.L (lift x)) (M.D (inc u)) := by
    have pol : geometric (polar F u.val)=polar (geometric F) (lift u.val) := by
      simp only [geometric,polar,smul_eq_C_mul,map_sum,map_mul,MvPolynomial.map_C,pderiv_map,lift,ι,extendVec]
    change ι (eval x (polar F u.val))=_
    rw [←eval_linearPullback,←M.polar_eq (hom.map _) (inc u),←show geometric (polar F u.val)=polar (geometric F) (inc u).val from pol]
    exact MvPolynomial.map_eval ..
  have dotEq (x : Vec k n) (u : U₀) : eval x (polar F u.val)=eval (P x) (D u) := by
    change _=eval (P x) (linearPullback R (polar F u.val))
    rw [eval_linearPullback]
    apply ι.injective
    rw [original,original,residual x]
  have injA : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    apply Submodule.finrank_eq_zero.mp
    have h := (vertex_kernel_rank F).2
    change effective F+finrank k A.ker=n at h
    omega
  refine ⟨P,D,pSur,fun x hx ↦ (kp x).mpr (M.ker (show lift x∈U from hx)),?_,?_,?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro u zero
    have vanish : polar F u.val=0 := MvPolynomial.funext fun x ↦ by rw [dotEq x u,zero,map_zero,map_zero]
    exact Subtype.ext (injA (vanish.trans (map_zero A).symm))
  · intro u
    exact homogeneous_linearPullback R (cubicPolar_homogeneous hom u.val)
  intro x u
  apply ι.injective
  have add : lift (x+u.val)=lift x+(inc u).val := funext fun i ↦ map_add ι _ _
  have val (y : Vec k n) : ι (eval y F)=eval (lift y) (geometric F) := MvPolynomial.map_eval ..
  rw [map_add,val,val,add,M.trans,←original,←dotEq]

/-- The effective eight-coordinate rank-three quadric family possesses
the original three-space and an original complete binary quadratic system. -/
theorem quadricImage_originalSquare {F : Poly k 8} (hom : F.IsHomogeneous 3) (eff : effective F=8)
    (sing : singularCodim F 3) (M : NormalForms (Alg k) 4 4) (model : M.hasModel (geometric F))
    (square : M.hasBinarySquareOutputs) :
    ∃ U : Submodule k (Vec k 8),finrank k U=3 ∧ squareSpace F U := by
  obtain ⟨e,dim,ec⟩ := sing
  have four : e=4 := by omega
  have bound : affineDim (singularCone (geometric F))≤4 := by rw [dim,four];rfl
  obtain ⟨U,three,h⟩ := hasBinarySquareOutputs_squareSpace M (geometric F) model square
  obtain ⟨W⟩ := (squareSpace_iff_nonempty U).mp h
  have desc := (squareFrame_descends W hom eff bound three).1
  exact ⟨planeFieldPoints k U,(baseSpace_finrank _).symm.trans ((congrArg (fun J : Submodule (Alg k) (Vec (Alg k) 8) ↦ finrank (Alg k) J) desc).trans three),
    squareFrame_ground W hom eff bound three⟩

end DimensionGrowth.BinaryOutputCoordinates
