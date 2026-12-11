/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.ResidualSystems.SingleLineResidualNormHeight
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryAllHeights
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineEffective
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.QuotientConeCounts

/-! The rational alternative for the original cubic, before discarding
vertices. On a nonzero base residual the cubic has either a descended
quaternary presentation or an actual anisotropic binary direction. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- The geometric base data tested on the same residual as the given
presentation. The last condition means the binary cubic on the line is
not identically zero. -/
def NormalForms.singleLineNonzeroResidual {k : Type} [Field k] {f : ℕ} (M : NormalForms k 4 f) : Prop :=
  singleLine M.base ∧ M.genericallyFinite ∧ (∀ y ≠ 0, affineDim (M.fiber y) ≤ 1) ∧
    ∃ p, M.mapValue p = 0 ∧ eval p M.residual ≠ 0

/-- The two alternatives live over the original field with every vertex
coordinate present. In the split case the nonzero residual remains
nonzero on the geometric base line of the descended presentation. -/
theorem singleLine_nonzeroResidual_groundAlternative {k : Type} [Field k] [CharZero k] {f n : ℕ}
    {F : Poly k n} (geo : geoForm 3 F) (model : geomNormal F 4 f NormalForms.singleLineNonzeroResidual) :
    (∃ H : NormalForms k 4 f, H.hasModel F ∧ H.geometricModel.singleLineNonzeroResidual) ∨
      Nonempty (RationalAnisotropicBinaryPlane F) := by
  let K := Alg k
  have effectiveF : effective F = f+4 := by
    obtain ⟨M,form,data⟩ := model
    exact genericallyFiniteNormal_effective geo.1 M form data.2.1
  obtain ⟨G,⟨_,M,⟨A,sur,repr⟩,line,gen,small,nonzero⟩,π,onto,values⟩ :=
    (geomNormal_effectivePresentation NormalForms.singleLineNonzeroResidual F).mp ⟨effectiveF,model⟩
  have dims : finrank K (Vec K (f+4)) = finrank K (Vec K f × Vec K 4) := by simp [finrank_prod]
  let J := LinearEquiv.ofBijective A ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mpr sur,sur⟩
  let E : Endpoint k (f+4) f 4 := ⟨G,Set.univ,Set.univ,J,M.outputs,M.quadratic,M.residual,M.cubic,
    fun _ ↦ Iff.rfl,fun _ _ ↦ Iff.rfl,repr⟩
  let U := geometricEndpointFreePlane E
  by_cases moves : ∃ σ : K ≃ₐ[k] K, geometricPlaneAction (f+4) σ U ≠ U
  · obtain ⟨σ,moved⟩ := moves
    obtain ⟨B⟩ := singleLine_nonzeroResidual_movingNormBlock E M.independent line gen small nonzero σ moved
    obtain ⟨s,right⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
    exact Or.inr ⟨B.numberFieldPlane.pullback π s (fun x ↦ LinearMap.congr_fun right x) values⟩
  have stable (σ : K ≃ₐ[k] K) : geometricPlaneAction (f+4) σ U = U := by
    by_contra different; exact moves ⟨σ,different⟩
  have hom := (surjectiveQuotient_geoForm π onto geo values).1
  obtain ⟨e,H,N,S,D,read,defined,onBase,form⟩ := stablePlane_rationalNormalFrameOnBase hom M J repr
    (fun σ x hx ↦ show extendVec σ.toRingHom x ∈ U from stable σ ▸
      (show extendVec σ.toRingHom x ∈ geometricPlaneAction (f+4) σ U from ⟨x,hx,rfl⟩))
  let R := H.geometricModel
  have coords (x) : R.mapValue x = D (M.mapValue (S x)) :=
    (funext fun i ↦ congrArg (eval x) (defined i).symm).trans (read x)
  obtain ⟨line',gen',small'⟩ := M.singleLineSmallFibre_changeCoordinates R S D coords line gen small
  obtain ⟨p,hp,nz⟩ := nonzero
  refine Or.inl ⟨H,⟨e.toLinearMap.comp π,e.surjective.comp onto,fun x ↦ ?_⟩,line',gen',small',S.symm p,?_,?_⟩
  · exact (values x).trans (by simpa only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,Prod.mk.eta,e.symm_apply_apply] using form (e (π x)).1 (e (π x)).2)
  · rw [coords,S.apply_symm_apply,hp,map_zero]
  · change eval (S.symm p) (geometric H.residual) ≠ 0
    rw [onBase _ (by rwa [S.apply_symm_apply]),S.apply_symm_apply]
    exact nz

/-- For a genuinely nonsplit original number-field equation the same
binary plane works at every height. Its Plücker height is the only
equation-dependent factor in the bound. -/
theorem singleLine_nonzeroResidual_nonsplitHeight (K : Type) [Field K] [NumberField K]
    (n : ℕ) [Nonempty (Fin n)] (η : ℝ) (pos : 0 < η) :
    ∃ C > (0 : ℝ), ∀ (f : ℕ) (F : Poly K n), geoForm 3 F →
      geomNormal F 4 f NormalForms.singleLineNonzeroResidual →
      (¬ ∃ H : NormalForms K 4 f, H.hasModel F ∧ H.geometricModel.singleLineNonzeroResidual) →
      ∃ P : RationalAnisotropicBinaryPlane F, ∀ R : ℝ, 2 ≤ R →
        CardBound (atHeight (hypersurface F) R) (C*planeHeight P.direction.range*R^((n:ℝ)-2+η)) := by
  obtain ⟨C,positive,count⟩ := RationalAnisotropicBinaryPlane.height_bound K n η pos
  refine ⟨C,positive,?_⟩
  intro f F geo model nonsplit
  obtain ⟨P⟩ := (singleLine_nonzeroResidual_groundAlternative geo model).resolve_left nonsplit
  exact ⟨P,fun R big ↦ count F P R geo big⟩

end DimensionGrowth
