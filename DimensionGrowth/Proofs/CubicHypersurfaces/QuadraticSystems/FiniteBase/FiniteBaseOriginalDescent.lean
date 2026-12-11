/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.GeometricSixPlaneDescent
public import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryAllHeights
public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.ConjugateModels.SixConjugateNormalLine
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.FiveOutputs.FiveSingleLineEffective
import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Sevenfolds.SevenfoldNormalPlaneImage
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FiveOutputs.Estimates.FiveTernaryFibres
import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.FibreDimension.FullImageFiniteFibres
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.FiveVariableModels.FiveSpaceResidualNormals
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeHessianPairs
import all DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagGalois
import all DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeQuadricRanks
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import DimensionGrowth.Proofs.Arithmetic.PointCounting.Hypersurfaces.ProjectiveEstimates

/-! Descent of the finite-base quaternary presentations in the count for four normal variables
with finite projective base. A conjugate free plane must project to points where the residual
cubic and every quadratic output vanish and the output differential has rank at most one. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- Seven independent quadrics cannot restrict independently to a ternary
plane. Thus every quaternary system of this size has full generic rank. -/
theorem quaternary_sevenOutputs_genericallyFinite {k : Type} [Field k] [CharZero k]
    {f : ℕ} (M : NormalForms k 4 f) (many : 7≤f) : M.genericallyFinite := by
  apply normalForms_genericallyFinite_of_rank
  by_contra! small
  obtain ⟨E,_,ind,_⟩ := quaternaryNormal_dominantPlane M (by omega) (fun z ↦ by have := small z; omega)
  let N : NormalForms k 3 f := ⟨_,fun i ↦ homogeneous_linearPullback E (M.quadratic i),ind,0,isHomogeneous_zero _ _ _⟩
  have := ternaryOutputs_le_six N
  omega

/-- At a nonzero normal projection of a conjugate free plane, the residual
vanishes even when singular points above other base directions exist. -/
theorem finiteBase_conjugateNormal_obstruction {k : Type} [Field k] {n f : ℕ}
    (E : Endpoint k n f 4) (ind : LinearIndependent (Alg k) E.H) (two : (2:Alg k)≠0)
    (base : (endpointNormalForms E ind).base.Finite) (σ : Alg k ≃ₐ[k] Alg k)
    (z : Vec (Alg k) n) (mem : z∈geometricPlaneAction n σ (geometricEndpointFreePlane E)) :
    let p := endpointNormalProjection E z
    (endpointNormalForms E ind).mapValue p=0 ∧ eval p E.G=0 ∧ (jacobian E.H p).rank≤1 ∧
      (jacobian E.H p)ᵀ *ᵥ (E.frame z).1 + gradientAt E.G p=0 := by
  let : NeZero (2:Alg k) := ⟨two⟩
  let M := endpointNormalForms E ind
  intro p
  have on : M.mapValue p=0 := funext (endpointConjugate_normalZero E two σ z mem)
  obtain ⟨J,cap,var⟩ := endpointConjugate_outputRank E two ind base σ
  have diff (x : Vec (Alg k) 4) : M.mapValue (x+p)-M.mapValue x=(jacobian E.H p).mulVecLin x := by
    funext i
    change eval (x+p) (M.outputs i)-eval x (M.outputs i)=(jacobian M.outputs p).row i ⬝ᵥ x
    rw [quadric_normalIncrement (M.quadratic i),show eval p (M.outputs i)=0 from congrFun on i,M.jacobian_quadric_row]
    ring
  have inc : (jacobian E.H p).mulVecLin.range≤J := by
    rintro _ ⟨x,rfl⟩
    exact diff x ▸ var p ⟨z,mem,rfl⟩ x
  have residual := (endpointPlaneLaws_conjugate E (geometricEndpointFreePlane E)
    (geometricEndpointFreePlane_laws E) σ).1 z mem
  change eval z (geometric E.F)=0 at residual
  rw [E.eqn] at residual
  change dot (E.frame z).1 (M.mapValue p)+eval p E.G=0 at residual
  rw [on,show dot (E.frame z).1 (0:Vec (Alg k) f)=0 from dotProduct_zero _,zero_add] at residual
  have sing : z∈singularCone (geometric E.F) := by
    obtain ⟨v,hv,rfl⟩ := mem
    obtain ⟨zero,crit⟩ := M.singular_of_normalZero E.frame.toLinearMap E.eqn v hv
    refine ⟨(geometricAut_eval σ E.F v).trans ((congrArg σ zero).trans σ.map_zero),fun i ↦ ?_⟩
    have d : pderiv i (geometric E.F)=geometric (pderiv i E.F) := pderiv_map ..
    change eval (extendVec σ.toRingHom v) (pderiv i (geometric E.F))=0
    rw [d,geometricAut_eval,←d,crit,map_zero]
  have sing₀ := M.singular_of_normalZero E.frame.toLinearMap E.eqn 0 (by simp)
  have hg : gradientAt (geometric E.F) z=gradientAt (geometric E.F) 0 := (funext sing.2).trans (funext sing₀.2).symm
  have grad₀ : gradientAt E.G 0=0 := by
    funext j
    change eval 0 (pderiv j E.G)=0
    rw [eval_zero]
    have deg : (pderiv j E.G).IsHomogeneous 2 := MvPolynomial.IsHomogeneous.pderiv (n:=3) E.cubic
    exact deg.coeff_eq_zero (d:=0) (by simp)
  have grad := (M.splitGradient_eq E.frame E.eqn z 0 hg).2
  simp only [map_zero,Prod.fst_zero,Prod.snd_zero,mulVec_zero,zero_add] at grad
  exact ⟨on,residual,(finrank_range_mulVecLin _).symm.le.trans ((Submodule.finrank_mono inc).trans cap),grad.trans grad₀⟩

/-- Eight independent quadrics rule out all moving free planes, for every
geometric base, by the rank budget for normal translations. -/
theorem eightOutput_freePlane_stable {k : Type} [Field k] {n f : ℕ} (E : Endpoint k n f 4)
    (ind : LinearIndependent (Alg k) E.H) (two : (2:Alg k)≠0) (many : 8≤f)
    (σ : Alg k ≃ₐ[k] Alg k) : geometricPlaneAction n σ (geometricEndpointFreePlane E)=geometricEndpointFreePlane E := by
  let K := Alg k
  let U := geometricEndpointFreePlane E
  let V := geometricPlaneAction n σ U
  let Z := V.map (endpointNormalProjection E)
  obtain ⟨J,rank,var⟩ := endpointConjugate_variationRank E two σ
  have price := quaternaryOutputs_variationDimension (endpointNormalForms E ind) Z J var
  have four : finrank K Z≤4 := Z.finrank_le.trans_eq (finrank_fin_fun K)
  change finrank K J≤finrank K Z at rank
  change f≤finrank K J+(4-finrank K Z).multichoose 2 at price
  have zero : finrank K Z=0 := by
    generalize hr : finrank K Z=r at four rank price ⊢
    interval_cases r <;> norm_num [Nat.multichoose_eq,Nat.choose] at * <;> omega
  apply Submodule.eq_of_le_of_finrank_eq _ (geometricPlaneAction_finrank σ U)
  intro z hz
  have mem : endpointNormalProjection E z∈Z := ⟨z,hz,rfl⟩
  exact (Submodule.mem_bot _).mp (Submodule.finrank_eq_zero.mp zero ▸ mem)

/-- A ramified direction can obstruct descent only if it is on the residual cubic. -/
@[expose] def ramifiedResidualBase {k : Type} [Field k] {f : ℕ} (M : NormalForms k 4 f) : Prop :=
  ∃ p : Vec k 4,p≠0 ∧ M.mapValue p=0 ∧ eval p M.residual=0 ∧ (jacobian M.outputs p).rank≤1 ∧
    ∃ a : Vec k f,(jacobian M.outputs p)ᵀ *ᵥ a + gradientAt M.residual p=0

private theorem ground_on_quotient {k : Type} [Field k] [CharZero k] {f : ℕ} {G : Poly k (f+4)}
    (M : NormalForms (Alg k) 4 f) (model : M.hasModel (geometric G))
    (stable : 8≤f ∨ M.base.Finite ∧ ¬ramifiedResidualBase M) :
    ∃ H : NormalForms k 4 f,H.hasModel G := by
  obtain ⟨L,onto,values⟩ := model
  let K := Alg k
  have dims : finrank K (Vec K (f+4))=finrank K (Vec K f × Vec K 4) := by simp [finrank_prod]
  let J := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mpr onto,onto⟩
  let E : Endpoint k (f+4) f 4 := ⟨G,Set.univ,Set.univ,J,M.outputs,M.quadratic,M.residual,M.cubic,
    fun _ ↦ Iff.rfl,fun _ _ ↦ Iff.rfl,values⟩
  apply normalForms_descend_of_stableKernel M L onto values
  intro σ U
  change geometricPlaneAction (f+4) σ (geometricEndpointFreePlane E)=geometricEndpointFreePlane E
  rcases stable with many|⟨finite,no⟩
  · exact eightOutput_freePlane_stable E M.independent (by norm_num) many σ
  apply Submodule.eq_of_le_of_finrank_eq _ (geometricPlaneAction_finrank σ _)
  intro z hz
  change endpointNormalProjection E z=0
  by_contra nz
  obtain ⟨on,res,one,grad⟩ := finiteBase_conjugateNormal_obstruction E M.independent (by norm_num) finite σ z hz
  exact no ⟨_,nz,on,res,one,(E.frame z).1,grad⟩

/-- The descended model presents the original cubic, over its ground field,
with all vertex coordinates retained. -/
theorem quaternary_original_ground_of_obstruction {k : Type} [Field k] [CharZero k] {n f : ℕ}
    {F : Poly k n} (hom : F.IsHomogeneous 3) (M : NormalForms (Alg k) 4 f) (model : M.hasModel (geometric F))
    (gen : M.genericallyFinite) (stable : 8≤f ∨ M.base.Finite ∧ ¬ramifiedResidualBase M) :
    ∃ H : NormalForms k 4 f,H.hasModel F := by
  let P (N : NormalForms (Alg k) 4 f) := 8≤f ∨ N.base.Finite ∧ ¬ramifiedResidualBase N
  obtain ⟨G,⟨_,N,norm,cond⟩,L,onto,values⟩ := (geomNormal_effectivePresentation P F).mp
    ⟨genericallyFiniteNormal_effective hom M model gen,M,model,stable⟩
  obtain ⟨H,T,sur,form⟩ := ground_on_quotient N norm cond
  exact ⟨H,T.comp L,sur.comp onto,fun x ↦ (values x).trans (form (L x))⟩

/-- No base condition is needed for descent at eight, nine or ten outputs. -/
theorem quaternary_eightOutputs_ground {k : Type} [Field k] [CharZero k] {n f : ℕ}
    {F : Poly k n} (hom : F.IsHomogeneous 3) (many : 8≤f) (M : NormalForms (Alg k) 4 f)
    (model : M.hasModel (geometric F)) : ∃ H : NormalForms k 4 f,H.hasModel F :=
  quaternary_original_ground_of_obstruction hom M model (quaternary_sevenOutputs_genericallyFinite M (by omega)) (Or.inl many)

/-- The six-output part of `Claim.finiteFourNormalBase` away from simultaneous ramification and residual
vanishing has the sharp original projective bound over every fixed number field. -/
theorem finiteBaseSix_noRamifiedResidual_sharp (ground : Claim.descendedSingularPlane)
    (k : Type) [Field k] [NumberField k] (n : ℕ) :
    sharp k n (fun F _ ↦ geomNormal F 4 6 (fun M ↦ M.base.Finite ∧ ¬ramifiedResidualBase M)) := by
  obtain ⟨C,pos,count⟩ := ground k n
  refine ⟨C,pos,?_⟩
  rintro F geo B two ⟨M,model,base,no⟩
  apply count F geo B two
  by_cases gen : M.genericallyFinite
  · exact quaternary_original_ground_of_obstruction geo.1 M model gen (Or.inr ⟨base,no⟩)
  exact sixQuaternary_geometricSmallImage_groundModel geo.1 M model gen

end DimensionGrowth
