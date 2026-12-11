/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.QuadricSystems.SingleLineQuadricGroundSquare
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularCodimensionInduction
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryAllHeights
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularConeGenerators
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricSingular
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FourOutputs.FourTernarySectionHessian
import Mathlib.Algebra.MvPolynomial.Funext

/-! Elimination and restoration of an arbitrary original vertex in the
rank-three quadric branch of the single-line count with surface image. -/
@[expose] public noncomputable section
open Module MvPolynomial
namespace DimensionGrowth.BinaryOutputCoordinates
variable {k : Type} [Field k] [CharZero k] {n : ℕ}

/-- A second vertex outside the coefficient space would enlarge an
already maximal linear singular plane. Inside the coefficient space
the independent derivatives leave exactly the presentation kernel. -/
theorem quaternaryNormal_effective_of_singularCodim {F : Poly k n} {f : ℕ}
    (cod : singularCodim F 3) (M : NormalForms (Alg k) 4 f) (model : M.hasModel (geometric F)) :
    effective F=f+4 := by
  let E := Alg k
  let G := geometric F
  obtain ⟨L,onto,values⟩ := model
  let T := (LinearMap.snd E _ _).comp L
  have surT : Function.Surjective T := Prod.snd_surjective.comp onto
  have free := T.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surT,finrank_top,finrank_fin_fun,finrank_fin_fun] at free
  change 4+finrank E T.ker=n at free
  obtain ⟨d,sd,cd⟩ := cod
  have inside (v : Vec E n) (hv : v∈vertex G) : v∈T.ker := by
    by_contra out
    have inc : ((T.ker⊔E ∙ v : Submodule E (Vec E n)) : Set _)⊆singularCone G := by
      intro x hx
      obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hw
      have sing := M.singular_of_normalZero L values u hu
      exact ⟨(eval_add_vertex G hv u a).trans sing.1,
        fun i ↦ (eval_add_vertex (pderiv i G) (vertex_pderiv G hv i) u a).trans (sing.2 i)⟩
    have cap := affineDim_mono inc
    rw [subspace_affineDim,Submodule.finrank_sup_span_singleton out,show affineDim (singularCone G)=d from sd] at cap
    have bound : finrank E T.ker+1≤d := by exact_mod_cast cap
    omega
  let A := Fintype.linearCombination E (fun i ↦ pderiv i G)
  have equal : A.ker=L.ker := by
    ext x
    constructor
    · intro hx
      have normal : (L x).2=0 := inside x hx
      have pol := normalModel_freePolar M L values x normal
      rw [show polar G x=0 from hx] at pol
      have vanish : (Fintype.linearCombination E M.outputs) (L x).1=0 := by
        apply MvPolynomial.funext
        intro y
        obtain ⟨z,h⟩ := onto (0,y)
        have v := congrArg (eval z) pol
        rw [map_zero,eval_linearPullback] at v
        change 0=eval (L z).2 _ at v
        rw [h] at v
        exact v.symm.trans (map_zero _).symm
      exact Prod.ext (M.independent.fintypeLinearCombination_injective (vanish.trans (map_zero _).symm)) normal
    · intro hx
      have zero : L x=0 := hx
      change polar G x=0
      rw [normalModel_freePolar M L values x (by rw [zero];rfl),zero]
      simp
  have dim := (vertex_kernel_rank G).2
  change effective G+finrank E A.ker=n at dim
  rw [equal] at dim
  have rk := L.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_prod] at rk
  simp only [finrank_fin_fun] at rk
  change f+4+finrank E L.ker=n at rk
  rw [←effective_baseChange (E:=E) F]
  change effective G=f+4
  exact Nat.add_right_cancel (dim.trans rk.symm)

/-- The four-output case used for the quadratic surface image. -/
theorem fourNormal_effective_of_singularCodim {F : Poly k n}
    (cod : singularCodim F 3) (M : NormalForms (Alg k) 4 4) (model : M.hasModel (geometric F)) :
    effective F=8 :=
  quaternaryNormal_effective_of_singularCodim cod M model

omit [CharZero k] in
theorem squareSpace_lift {m : ℕ} {F : Poly k n} {G : Poly k m}
    (P : Vec k n →ₗ[k] Vec k m) (onto : Function.Surjective P)
    (values : ∀ x,eval x F=eval (P x) G) {U : Submodule k (Vec k m)}
    (dim : finrank k U=3) (frame : squareSpace G U) :
    ∃ V : Submodule k (Vec k n),finrank k V=3 ∧ squareSpace F V := by
  obtain ⟨R,inv⟩ := P.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
  have right (x) : P (R x)=x := DFunLike.congr_fun inv x
  let j := R.comp U.subtype
  have ji : Function.Injective j := (show Function.LeftInverse P R from right).injective.comp Subtype.val_injective
  let e := LinearEquiv.ofInjective j ji
  obtain ⟨L,D,sur,ker,inj,quad,tr⟩ := frame
  refine ⟨j.range,(LinearMap.finrank_range_of_inj ji).trans dim,L.comp P,D.comp e.symm.toLinearMap,
    sur.comp onto,?_,inj.comp e.symm.injective,fun u ↦ quad _,?_⟩
  · rintro _ ⟨u,rfl⟩
    change L (P (R u.val))=0
    rw [right];exact ker u.property
  intro x v
  let u := e.symm v
  have image : R u.val=v.val := congrArg Subtype.val (e.apply_symm_apply v)
  rw [←image,values,values,map_add,right,tr (P x) u]
  rfl

/-- Every rank-three quadric model in the original `Claim.singleLineSurfaceImage` family has an
original-field three-space with full binary square translations, for
arbitrary ambient dimension and arbitrary original vertex. -/
theorem quadricImage_originalSquare_allVertices {F : Poly k n} (geo : geoForm 3 F) (cod : singularCodim F 3)
    (shape : geomNormal F 4 4 NormalForms.hasBinarySquareOutputs) :
    ∃ U : Submodule k (Vec k n),finrank k U=3 ∧ squareSpace F U := by
  have rk : effective F=8 := by
    obtain ⟨M,model,_⟩ := shape
    exact fourNormal_effective_of_singularCodim cod M model
  obtain ⟨G,⟨full,codG⟩,P,sur,values⟩ := (effective_singularCodim_presentation F geo 3).mp ⟨rk,cod⟩
  obtain ⟨N,pres,sq⟩ := (geomNormal_iff_of_fullEffectiveQuotient (t:=4) (f:=4)
    NormalForms.hasBinarySquareOutputs F G P sur values full).mp shape
  obtain ⟨U,dim,frame⟩ := quadricImage_originalSquare (surjectiveQuotient_geoForm P sur geo values).1 full codG N pres sq
  exact squareSpace_lift P sur values dim frame

end DimensionGrowth.BinaryOutputCoordinates
