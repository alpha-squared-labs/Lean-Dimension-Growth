/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.PolynomialModels.SixOutputCubicAxisSystem
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.Estimates.SixOutputMovingAxisPhase
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.SixOutputs.Estimates.SixOutputMovingAxisPhase
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryTernaryProjective
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.BaseLineModels.BaseLineRationalFrames

/-! A nonvanishing residual cubic on the rank-one base direction forces
the six-dimensional free plane to descend. The residual on the marked
point is preserved when the rational complement is chosen. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

theorem sixOutput_cubicAxis_freePlane_stable {k : Type} [Field k] {n : ℕ}
    (E : Endpoint k n 6 4) (li : LinearIndependent (Alg k) E.H) (two : (2:Alg k) ≠ 0)
    (shape : sixOutputCubicAxisSystem (endpointNormalForms E li)) (σ : Alg k ≃ₐ[k] Alg k) :
    geometricPlaneAction n σ (geometricEndpointFreePlane E) = geometricEndpointFreePlane E := by
  obtain ⟨line,gen,small,p,_,_,rank,nonzero⟩ := shape
  by_contra moved
  obtain ⟨g,_,_,_,_,_,base,_,unique,project,_⟩ :=
    sixOutput_movingRankOne E li two line gen small ⟨σ,moved⟩
  obtain ⟨w,over,singular⟩ := conjugate_singularLift E li g σ moved (project σ)
  obtain ⟨a,eq⟩ := Submodule.mem_span_singleton.mp (unique p rank.le)
  have van := E.eqn w
  change eval w (geometric E.F) = dot (E.frame w).1 ((endpointNormalForms E li).mapValue (E.frame w).2) +
    eval (E.frame w).2 E.G at van
  rw [singular.1,over,base,show dot (E.frame w).1 0 = 0 from dotProduct_zero _,zero_add] at van
  apply nonzero
  change eval p E.G = 0
  rw [←eq,E.cubic.eval_smul,←van,mul_zero]

/-- Changing the two bases preserves the geometric base line, the
general finite fibre and the dimension bound at every nonzero output. -/
theorem NormalForms.singleLineSmallFibre_changeCoordinates {K : Type} [Field K] [IsAlgClosed K] {f : ℕ}
    (M R : NormalForms K 4 f) (S : Vec K 4 ≃ₗ[K] Vec K 4) (D : Vec K f ≃ₗ[K] Vec K f)
    (coords : ∀ x, R.mapValue x = D (M.mapValue (S x))) (line : singleLine M.base)
    (gen : M.genericallyFinite) (small : ∀ y ≠ 0, affineDim (M.fiber y) ≤ 1) :
    singleLine R.base ∧ R.genericallyFinite ∧ ∀ y ≠ 0, affineDim (R.fiber y) ≤ 1 := by
  refine ⟨?_,M.genericallyFinite_changeOutputCoordinates R S D coords gen,?_⟩
  · obtain ⟨U,dim,fibre⟩ := normalForms_singleLine_zeroFiber M line
    let W := U.comap S.toLinearMap
    have rk := (Submodule.equivMapOfInjective S.toLinearMap S.injective W).finrank_eq
    rw [Submodule.map_comap_eq_of_surjective S.surjective] at rk
    refine ⟨W,rk.trans dim,Set.ext fun x ↦ ?_⟩
    change R.mapValue x.rep = 0 ↔ S x.rep ∈ U
    rw [coords,D.map_eq_zero_iff]
    exact Set.ext_iff.mp fibre _
  · intro y ny
    have pull : R.fiber y = S.toLinearMap ⁻¹' M.fiber (D.symm y) := by
      ext x
      change R.mapValue x = y ↔ M.mapValue (S x) = D.symm y
      rw [coords,D.eq_symm_apply]
    rw [pull,affineDim_surjection_preimage _ S.surjective,S.ker,finrank_bot,Nat.cast_zero,add_zero]
    exact small _ (fun hz ↦ ny (D.symm.map_eq_zero_iff.mp hz))

/-- Rational free and complementary coordinates for the original cubic,
with the nonzero residual on its geometric rank-one axis retained. -/
theorem sixOutput_cubicAxis_rationalFrame {k : Type} [Field k] [IsGalois k (Alg k)]
    (two : (2:Alg k) ≠ 0) {F : Poly k 10} (hom : F.IsHomogeneous 3)
    (model : geomNormal F 4 6 sixOutputCubicAxisSystem) :
    ∃ (e : Vec k 10 ≃ₗ[k] (Vec k 6 × Vec k 4)) (H : NormalForms k 4 6),
      sixOutputCubicAxisSystem H.geometricModel ∧
        ∀ a x, eval (e.symm (a,x)) F = dot a (H.mapValue x) + eval x H.residual := by
  let K := Alg k
  let : NeZero (2:K) := ⟨two⟩
  obtain ⟨M,⟨L,onto,values⟩,shape⟩ := model
  have dims : finrank K (Vec K 10) = finrank K (Vec K 6 × Vec K 4) := by simp [finrank_prod]
  let J := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mpr onto,onto⟩
  let E : Endpoint k 10 6 4 := ⟨F,Set.univ,Set.univ,J,M.outputs,M.quadratic,M.residual,M.cubic,
    fun _ ↦ Iff.rfl,fun _ _ ↦ Iff.rfl,values⟩
  have stable := sixOutput_cubicAxis_freePlane_stable E M.independent two shape
  obtain ⟨e,H,N,S,D,read,defined,onBase,form⟩ := stablePlane_rationalNormalFrameOnBase hom M J values
    (fun σ x hx ↦ show extendVec σ.toRingHom x ∈ geometricEndpointFreePlane E from
      stable σ ▸ (show extendVec σ.toRingHom x ∈ geometricPlaneAction 10 σ (geometricEndpointFreePlane E) from ⟨x,hx,rfl⟩))
  let R := H.geometricModel
  have coords (x) : R.mapValue x = D (M.mapValue (S x)) :=
    (funext fun i ↦ congrArg (eval x) (defined i).symm).trans (read x)
  obtain ⟨line,gen,small,p,np,on,rank,nonzero⟩ := shape
  obtain ⟨line',gen',small'⟩ := M.singleLineSmallFibre_changeCoordinates R S D coords line gen small
  refine ⟨e,H,⟨line',gen',small',?_⟩,form⟩
  · have base : M.mapValue (S (S.symm p)) = 0 := by rwa [S.apply_symm_apply]
    refine ⟨S.symm p,fun h ↦ np (S.symm.map_eq_zero_iff.mp h),?_,?_,?_⟩
    · rw [coords,base,map_zero]
    · rw [M.jacobianRank_changeCoordinates R S D coords,S.apply_symm_apply,rank]
    · change eval (S.symm p) (geometric H.residual) ≠ 0
      rwa [onBase _ base,S.apply_symm_apply]

end DimensionGrowth
