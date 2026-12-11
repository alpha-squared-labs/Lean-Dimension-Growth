/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.AxisModels.SixOutputDoubleAxisSystem
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.AxisModels.SixOutputSingularAxisReduction
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.AxisModels.SixOutputSingularAxisReduction
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.AxisModels.SixOutputSimpleAxisDescent
import all DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldConeSingularLifts
import all DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagGalois
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.ConjugateSixPlanePolars
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarBinaryPresentation
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.GeometricSixPlanePair
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.GoodSurfaceFrames

/-! In the moving pair, the five polars of the intersection recover the
full eight-dimensional base space of either free plane. -/
public noncomputable section
open Matrix MvPolynomial Module
open scoped Classical
namespace DimensionGrowth
variable {k : Type} [Field k] [IsGalois k (Alg k)] [NeZero (2:Alg k)]

/-- When the free plane moves, both conjugate six-planes have the same
eight-dimensional locus of common polar zeros in the ten original
coordinates. That linear space is Galois stable. -/
theorem sixOutput_movingBasePlane_stable (E : Endpoint k 10 6 4)
    (li : LinearIndependent (Alg k) E.H) (gen : (endpointNormalForms E li).genericallyFinite)
    (moving : ∃ τ : Alg k ≃ₐ[k] Alg k,geometricPlaneAction 10 τ (geometricEndpointFreePlane E)≠geometricEndpointFreePlane E)
    (V : Submodule (Alg k) (Vec (Alg k) 4)) (dv : finrank (Alg k) V=2)
    (base : ∀ x,(endpointNormalForms E li).mapValue x=0 ↔ x∈V)
    (τ : Alg k ≃ₐ[k] Alg k) :
    let W := V.comap (endpointNormalProjection E)
    geometricPlaneAction 10 τ W=W := by
  let K := Alg k
  let ι := algebraMap k K
  let N := endpointNormalProjection E
  intro W
  obtain ⟨σ,I,_,π,u,M,_,core,_,_,_,onto,_,span,pol,sub,_⟩ := sixQuaternary_movingPolars E li gen moving
  have free (i : Fin 5) : extendVec ι (u i)∈geometricEndpointFreePlane E := by
    have mem : u i∈I := span ▸ Submodule.subset_span (Set.mem_range_self i)
    have into : extendVec ι (u i)∈baseSpace I := Submodule.subset_span ⟨_,mem,rfl⟩
    rw [core] at into
    exact into.1
  have polar (x : Vec K 10) (hx : x∈W) (i) : eval x (geometric (DimensionGrowth.polar E.F (u i)))=0 := by
    rw [extendPolar,endpointFreeSlope_polar E _ (free i)]
    change (fun j ↦ eval (E.frame x).2 (E.H j)) ⬝ᵥ (E.frame (extendVec ι (u i))).1=0
    rw [show (fun j ↦ eval (E.frame x).2 (E.H j))=0 from (base _).mpr hx,zero_dotProduct]
  let P := (π.toMatrix'.map ι).mulVecLin
  have sur : Function.Surjective P := geometricQuotient_surjective π onto
  obtain ⟨b,radial⟩ := normalForms_radialBase_of_subsingleton M.geometricModel sub
  let Z := (K ∙ b).comap P
  have root (x : Vec K 10) (h : ∀ i,eval x (geometric (DimensionGrowth.polar E.F (u i)))=0) : x∈Z := by
    apply radial
    intro i
    have eq := h i
    rwa [pol i,geometric,linearPullback_baseChange,eval_linearPullback] at eq
  have dimP := P.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,finrank_fin_fun,finrank_fin_fun] at dimP
  have dimZ : finrank K Z≤8 := by
    have dim := quotientComap_finrank P sur (K ∙ b)
    have one : finrank K (K ∙ b)≤1 := (finrank_span_le_card _).trans (by simp)
    change finrank K (K ∙ b)+finrank K P.ker=finrank K Z at dim
    omega
  have surN : Function.Surjective N := fun y ↦ ⟨E.frame.symm (0,y),congrArg Prod.snd (E.frame.apply_symm_apply _)⟩
  have dimW : finrank K W=8 := by
    have dim := quotientComap_finrank N surN V
    change finrank K V+finrank K N.ker=finrank K W at dim
    rw [dv,show finrank K N.ker=6 from endpointFramePlane_finrank E.frame] at dim
    exact dim.symm
  have equal : W=Z := Submodule.eq_of_le_of_finrank_le (fun x hx ↦ root x (polar x hx)) (dimZ.trans dimW.ge)
  have other : geometricPlaneAction 10 τ W≤Z := by
    rintro _ ⟨x,hx,rfl⟩
    exact root _ (fun i ↦ (geometricAut_eval τ _ x).trans ((congrArg τ (polar x hx i)).trans τ.map_zero))
  exact Submodule.eq_of_le_of_finrank_eq (equal ▸ other) (geometricPlaneAction_finrank τ W)

/-- The polar in the marked direction must vanish on the entire common
zero plane whenever a conjugate free plane moves. -/
theorem sixOutput_doubleAxis_freePlane_stable (E : Endpoint k 10 6 4)
    (li : LinearIndependent (Alg k) E.H) (shape : sixOutputDoubleAxisSystem (endpointNormalForms E li))
    (τ : Alg k ≃ₐ[k] Alg k) : geometricPlaneAction 10 τ (geometricEndpointFreePlane E)=geometricEndpointFreePlane E := by
  let K := Alg k
  let M := endpointNormalForms E li
  let U := geometricEndpointFreePlane E
  let V := geometricPlaneAction 10 τ U
  obtain ⟨line,gen,small,p,np,hp,rp,_,_,w,hw,nw⟩ := shape
  by_contra moved
  have mv : ∃ σ : K ≃ₐ[k] K,geometricPlaneAction 10 σ U≠U := ⟨τ,moved⟩
  obtain ⟨g,_,_,_,_,_,_,_,unique,projection,_⟩ := sixOutput_movingRankOne E li (NeZero.ne _) line gen small mv
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (unique p rp.le)
  have nc : c≠0 := fun h ↦ np (by simpa only [h,zero_smul] using hc.symm)
  have incl : K ∙ g≤K ∙ p := by
    apply (Submodule.span_singleton_le_iff_mem ..).mpr
    exact Submodule.mem_span_singleton.mpr ⟨c⁻¹,by rw [←hc,inv_smul_smul₀ nc]⟩
  have notLe : ¬V≤U := fun h ↦ moved (Submodule.eq_of_le_of_finrank_eq h (geometricPlaneAction_finrank τ U))
  obtain ⟨y,hy,no⟩ := not_le_iff_exists_mem_notMem.mp notLe
  obtain ⟨s,hs⟩ := Submodule.mem_span_singleton.mp (incl (projection τ (show endpointNormalProjection E y∈
    V.map (endpointNormalProjection E) from ⟨y,hy,rfl⟩)))
  change s • p=(E.frame y).2 at hs
  have ns : s≠0 := fun h ↦ no (show (E.frame y).2=0 by simpa only [h,zero_smul] using hs.symm)
  let v := s⁻¹ • y
  have over : (E.frame v).2=p := by
    change (E.frame (s⁻¹ • y)).2=p
    rw [map_smul]
    change s⁻¹ • (E.frame y).2=p
    rw [show (E.frame y).2=s • p from hs.symm,inv_smul_smul₀ ns]
  obtain ⟨B,dim,fibre⟩ := normalForms_singleLine_zeroFiber M line
  have base (x : Vec K 4) : M.mapValue x=0 ↔ x∈B := Set.ext_iff.mp fibre x
  let W := B.comap (endpointNormalProjection E)
  have stable : geometricPlaneAction 10 τ W=W := sixOutput_movingBasePlane_stable E li gen mv B dim base τ
  let x := E.frame.symm (0,w)
  have coord : E.frame x=(0,w) := E.frame.apply_symm_apply _
  have inW : x∈W := by change (E.frame x).2∈B;rw [coord]; exact (base _).mp hw
  have pair (z : Vec K 10) (hz : z∈W) (d : Vec K 10) (hd : d∈U) :
      d ⬝ᵥ gradientAt (geometric E.F) z=0 := by
    rw [←show eval z (DimensionGrowth.polar (geometric E.F) d)=d ⬝ᵥ gradientAt (geometric E.F) z from eval_polar_eq_dot_gradient ..,
      endpointFreeSlope_polar E d hd]
    change (M.mapValue (E.frame z).2) ⬝ᵥ (E.frame d).1=0
    rw [show M.mapValue (E.frame z).2=0 from (base _).mpr hz,zero_dotProduct]
  obtain ⟨d,hd,ed⟩ := (show v∈V from V.smul_mem _ hy)
  obtain ⟨t,ht,et⟩ := (show x∈geometricPlaneAction 10 τ W from by rw [stable]; exact inW)
  have gx : gradientAt (geometric E.F) x=extendVec τ.toRingHom (gradientAt (geometric E.F) t) := by
    funext i
    change eval x (pderiv i (geometric E.F))=τ (eval t (pderiv i (geometric E.F)))
    rw [←et,show pderiv i (geometric E.F)=geometric (pderiv i E.F) from pderiv_map ..]
    exact geometricAut_eval τ _ t
  have van : v ⬝ᵥ gradientAt (geometric E.F) x=0 := by
    rw [←ed,gx]
    exact (τ.toRingHom.map_dotProduct _ _).symm.trans ((congrArg τ (pair t ht d hd)).trans τ.map_zero)
  apply nw
  have h := normalModel_basePolar M E.frame.toLinearMap E.eqn x v (by simpa only [LinearEquiv.coe_toLinearMap,coord] using hw)
  have same {n : ℕ} (u w : Vec K n) : dot u w=u ⬝ᵥ w := rfl
  simpa only [LinearEquiv.coe_toLinearMap,coord,over,eval_polar_eq_dot_gradient,same,van,Pi.zero_apply,
    zero_mul,Finset.sum_const_zero,zero_add] using h.symm

/-- Descent preserves the singular lift and the derivative of the
residual on the binary base in the marked direction. -/
theorem sixOutput_doubleAxis_rationalFrame [NeZero (3:Alg k)]
    {F : Poly k 10} (hom : F.IsHomogeneous 3) (model : geomNormal F 4 6 sixOutputDoubleAxisSystem) :
    ∃ (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4)) (H : NormalForms k 4 6),
      sixOutputDoubleAxisSystem H.geometricModel ∧
      ∀ a x,eval (e.symm (a,x)) F=dot a (H.mapValue x)+eval x H.residual := by
  let K := Alg k
  obtain ⟨M,⟨L,onto,values⟩,shape⟩ := model
  have dims : finrank K (Vec K 10) = finrank K (Vec K 6 × Vec K 4) := by simp [finrank_prod]
  let J := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mpr onto,onto⟩
  let E : Endpoint k 10 6 4 := ⟨F,Set.univ,Set.univ,J,M.outputs,M.quadratic,M.residual,M.cubic,
    fun _ ↦ Iff.rfl,fun _ _ ↦ Iff.rfl,values⟩
  have stable := sixOutput_doubleAxis_freePlane_stable E M.independent shape
  obtain ⟨e,H,N,S,D,read,defined,⟨B,shear⟩,form⟩ := stablePlane_rationalNormalFrameWithShear hom M J values
    (fun σ x hx ↦ show extendVec σ.toRingHom x ∈ geometricEndpointFreePlane E from
      stable σ ▸ (show extendVec σ.toRingHom x ∈ geometricPlaneAction 10 σ (geometricEndpointFreePlane E) from ⟨x,hx,rfl⟩))
  let R := H.geometricModel
  have coords (x) : R.mapValue x = D (M.mapValue (S x)) :=
    (funext fun i ↦ congrArg (eval x) (defined i).symm).trans (read x)
  obtain ⟨line,gen,small,p,np,on,rank,van,⟨a,kill⟩,w,hw,nw⟩ := shape
  obtain ⟨line',gen',small'⟩ := M.singleLineSmallFibre_changeCoordinates R S D coords line gen small
  have base : R.mapValue (S.symm p)=0 := by rw [coords,S.apply_symm_apply,on,map_zero]
  have zero : R.mapValue (S.symm w)=0 := by rw [coords,S.apply_symm_apply,hw,map_zero]
  have pol := (quadraticAxis_shearPolar M R S D B coords shear (S.symm w) (S.symm p) zero
    (singleLine_baseJacobian _ line' _ _ zero base)).2
  rw [S.apply_symm_apply,S.apply_symm_apply] at pol
  refine ⟨e,H,⟨line',gen',small',S.symm p,fun h ↦ np (S.symm.map_eq_zero_iff.mp h),base,?_,?_,?_,
    S.symm w,zero,fun h ↦ nw (pol.symm.trans h)⟩,form⟩
  · rw [M.jacobianRank_changeCoordinates R S D coords,S.apply_symm_apply,rank]
  · change eval (S.symm p) (geometric H.residual)=0
    rw [shear,S.apply_symm_apply,on,show dot (B (S.symm p)) 0=0 from dotProduct_zero _,zero_add,van]
  · apply singularAxis_coefficients
    intro x jx
    obtain ⟨ker,h⟩ := quadraticAxis_shearPolar M R S D B coords shear (S.symm p) x base jx
    rw [S.apply_symm_apply] at ker h
    have v := congrArg (fun z : Vec K 4 ↦ S x ⬝ᵥ z) kill
    rw [dotProduct_add,dotProduct_transpose_mulVec,ker,dotProduct_zero,zero_add,dotProduct_zero] at v
    exact h.trans v

end DimensionGrowth
