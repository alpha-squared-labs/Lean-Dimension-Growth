/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarGeometricPlanePair
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.EffectiveCoordinateSection
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.GeometricSixPlaneDescent
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.GoodSurfaceFrames
import all DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagGalois
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.QuotientConeCounts
import DimensionGrowth.Proofs.AlgebraicGeometry.Incidence.Grassmannians.GrassmannAnnihilator

/-! A moving geometric flag admits a ten-variable section obtained by
retaining original coordinate axes, so its equation has the same
coefficient bound as the original integral cubic. -/

public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.SixPolarBinaryModel
variable {k : Type} [Field k] {n : ℕ}

theorem PlanePairOver.pullback {G : Poly k 10} (h : PlanePairOver G)
    (T : Vec k 10 →ₗ[k] Vec k 10) (onto : Function.Surjective T) :
    PlanePairOver (linearPullback T G) := by
  obtain ⟨M,L,sur,form,gen,V,sing,i,j⟩ := h
  let U := ((LinearMap.snd k (Vec k 6) (Vec k 4)).comp L).ker
  have inj : Function.Injective T := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr onto
  have dim (W : Submodule k (Vec k 10)) : finrank k (W.comap T) = finrank k W := by
    have zero : T.ker = ⊥ := LinearMap.ker_eq_bot.mpr inj
    have zd : finrank k T.ker = 0 := Submodule.finrank_eq_zero.mpr zero
    exact (quotientComap_finrank T onto W).symm.trans (by rw [zd,Nat.add_zero])
  refine ⟨M,L.comp T,sur.comp onto,fun x ↦ (eval_linearPullback T x G).trans (form _),gen,
    V.comap T,fun x hx ↦ singularPullback T (sing hx),?_,?_⟩
  · change finrank k ((U.comap T) ⊓ V.comap T : Submodule k _) = 5
    rw [← Submodule.comap_inf,dim]; exact i
  · change finrank k ((U.comap T) ⊔ V.comap T : Submodule k _) = 7
    have cover (W : Submodule k (Vec k 10)) : W ≤ T.range := LinearMap.range_eq_top.mpr onto ▸ le_top
    rw [← Submodule.comap_sup_of_injective inj (cover U) (cover V),dim]; exact j

theorem GeometricPlanePair.pullback {G : Poly k 10} (h : GeometricPlanePair G)
    (T : Vec k 10 →ₗ[k] Vec k 10) (onto : Function.Surjective T) :
    GeometricPlanePair (linearPullback T G) := by
  unfold GeometricPlanePair geometric
  rw [linearPullback_baseChange]
  exact PlanePairOver.pullback h _ (geometricQuotient_surjective T onto)

private theorem conjugatePlane_singular (E : Endpoint k 10 6 4)
    (indep : LinearIndependent (Alg k) E.H) (σ : Alg k ≃ₐ[k] Alg k) :
    (geometricPlaneAction 10 σ (geometricEndpointFreePlane E) : Set _) ⊆
      singularCone (geometric E.F) := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨zero,ds⟩ := (endpointNormalForms E indep).singular_of_normalZero E.frame.toLinearMap E.eqn x hx
  refine ⟨(geometricAut_eval σ E.F x).trans ((congrArg σ zero).trans σ.map_zero),fun i ↦ ?_⟩
  have der : pderiv i (geometric E.F)=geometric (pderiv i E.F) := pderiv_map ..
  change eval (extendVec σ.toRingHom x) (pderiv i (geometric E.F))=0
  rw [der,geometricAut_eval,←der,ds,map_zero]

/-- The same section retains geometric integrality, the effective rank
and the marked pair. Its coefficients are selected original coefficients. -/
theorem moving_coordinateSection [CharZero k] {F : Poly k n} (geo : geoForm 3 F)
    (moved : movingSixQuaternaryPlane F) :
    effective F = 10 ∧ ∃ a : Fin 10 ↪ Fin n, let S := killCompl a.injective F
      geoForm 3 S ∧ effective S = 10 ∧ GeometricPlanePair S := by
  have polarModel := movingSixQuaternaryPlane_polarQuotient geo moved
  obtain ⟨M,L,sur,form,_,gen,_⟩ := moved
  have rank := (sixQuaternary_geometricVertexQuotient geo M gen L sur form).1
  obtain ⟨G,Q,onto,_,eq,geoG,E,indep,σ,I,D,_,_,_,eG,generic,_,core,hull,ri,rd,_⟩ :=
    polarModel
  have marked : GeometricPlanePair G := by
    rw [←eG]
    refine ⟨endpointNormalForms E indep,E.frame.toLinearMap,E.frame.surjective,E.eqn,generic,
      geometricPlaneAction 10 σ (geometricEndpointFreePlane E),conjugatePlane_singular E indep σ,?_,?_⟩
    · exact (congrArg (fun W : Submodule (Alg k) (Vec (Alg k) 10) ↦ finrank (Alg k) W) core).symm.trans ((baseSpace_finrank I).trans ri)
    · exact (congrArg (fun W : Submodule (Alg k) (Vec (Alg k) 10) ↦ finrank (Alg k) W) hull).symm.trans ((baseSpace_finrank D).trans rd)
  obtain ⟨a,bij⟩ := exists_bijective_coordinateSection Q onto
  let T := Q.comp (binaryColumnMap a)
  let e := LinearEquiv.ofBijective T bij
  let S := killCompl a.injective F
  have sec : S = linearPullback T G := by
    rw [show S=killCompl a.injective F from rfl,coordinateSection_eq_pullback,eq,←linearPullback_comp_apply]
  have values (y) : eval y G = eval (e.symm y) S := by
    rw [sec,eval_linearPullback,show T (e.symm y)=y from e.apply_symm_apply y]
  refine ⟨rank,a,surjectiveQuotient_geoForm e.symm.toLinearMap e.symm.surjective geoG values,?_,
    (show GeometricPlanePair S by rw [sec]; exact GeometricPlanePair.pullback marked T bij.2)⟩
  have rG := surjectiveQuotient_effective Q onto (F:=F) (G:=G) (fun x ↦ eq ▸ eval_linearPullback Q x G)
  exact (surjectiveQuotient_effective e.symm.toLinearMap e.symm.surjective values).symm.trans (rG.symm.trans rank)

end DimensionGrowth.SixPolarBinaryModel
