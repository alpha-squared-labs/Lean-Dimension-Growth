/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.BaseFree.BaseFreeNormalResidueQuotient
public import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.GenericallyFiniteNormalVertex
public import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointGaloisHull
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricSpanInduction
import DimensionGrowth.Proofs.CubicHypersurfaces.EffectiveRankEight.CoordinateModels.EightEffectiveOppositePullback
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.QuotientConeCounts
import Mathlib.Algebra.MvPolynomial.Funext

/-! The actual geometric presentation factors through a ten-dimensional
quotient defined over the ground field, with its full free plane recovered
by inverse image on the original coordinates. -/

@[expose] public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- Even for a moving plane the vertex quotient of a generically finite
six-output presentation is rational. The given geometric map factors
linearly through that very quotient. -/
theorem sixQuaternary_geometricVertexQuotient {k : Type} [Field k] [CharZero k] {n : ℕ} {F : Poly k n}
    (geo : geoForm 3 F) (M : NormalForms (Alg k) 4 6) (gen : M.genericallyFinite)
    (L : Vec (Alg k) n →ₗ[Alg k] Vec (Alg k) 6 × Vec (Alg k) 4) (onto : Function.Surjective L)
    (form : ∀ x,eval x (geometric F)=dot (L x).1 (M.mapValue (L x).2)+eval (L x).2 M.residual) :
    effective F=10 ∧ ∃ (G : Poly k 10) (Q : Vec k n →ₗ[k] Vec k 10)
      (C : Vec (Alg k) 10 ≃ₗ[Alg k] Vec (Alg k) 6 × Vec (Alg k) 4),
      Function.Surjective Q ∧ (Q.ker:Set _)=vertex F ∧ F=linearPullback Q G ∧ geoForm 3 G ∧
      (∀ x,L x=C ((Q.toMatrix'.map (algebraMap k (Alg k))).mulVecLin x)) ∧
      ∀ x,eval x (geometric G)=dot (C x).1 (M.mapValue (C x).2)+eval (C x).2 M.residual := by
  let K := Alg k
  let H := splitEndpointCoordinates K 6 4
  let P := H.symm.toLinearMap.comp L
  have sur : Function.Surjective P := H.symm.surjective.comp onto
  obtain ⟨S,right⟩ := P.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr sur)
  have lift (y) : L (S y)=H y := H.symm.injective (by rw [H.symm_apply_apply];exact DFunLike.congr_fun right y)
  let W := linearPullback S (geometric F)
  have canon (x : Vec K 10) : eval x W=dot (H x).1 (M.mapValue (H x).2)+eval (H x).2 M.residual :=
    (eval_linearPullback S x (geometric F)).trans ((form (S x)).trans (by rw [lift]))
  have values (x) : eval x (geometric F)=eval (P x) W := by rw [canon,show H (P x)=L x from H.apply_symm_apply _];exact form x
  have eff := M.genericallyFinite_effective ⟨H.toLinearMap,H.surjective,canon⟩ gen (homogeneous_linearPullback S (geo.1.map _))
  have raw : effective (geometric F)=10 := (surjectiveQuotient_effective P sur values).trans eff
  have rank := (effective_baseChange (E:=K) F).symm.trans raw
  obtain ⟨G,Q,surQ,kerQ,eq⟩ := effective_presentation_with_kernel F rank
  let T := (Q.toMatrix'.map (algebraMap k K)).mulVecLin
  have ontoT : Function.Surjective T := geometricQuotient_surjective Q surQ
  obtain ⟨J,inv⟩ := T.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr ontoT)
  have restore (y) : T (J y)=y := DFunLike.congr_fun inv y
  have eqP : geometric F=linearPullback P W := MvPolynomial.funext fun x ↦ (values x).trans (eval_linearPullback P x W).symm
  have eqT : geometric F=linearPullback T (geometric G) := eq ▸ linearPullback_baseChange (algebraMap k K) Q G
  have kernels : P.ker=T.ker := SetLike.coe_injective ((surjectiveQuotient_vertex_of_effective P sur W eqP raw).symm.trans
    (surjectiveQuotient_vertex_of_effective T ontoT (geometric G) eqT raw))
  let B := L.comp J
  have factors (x) : L x=B (T x) := by
    have z : x-J (T x)∈T.ker := by change T (x-J (T x))=0;rw [map_sub,restore,sub_self]
    have kP : P (x-J (T x))=0 := (show x-J (T x)∈P.ker from kernels ▸ z)
    have diff : L (x-J (T x))=0 := H.symm.injective (kP.trans H.symm.map_zero.symm)
    exact sub_eq_zero.mp ((map_sub L x (J (T x))).symm.trans diff)
  have full : Function.Surjective B := fun y ↦ by
    obtain ⟨x,rfl⟩ := onto y
    exact ⟨T x,(factors x).symm⟩
  have dims : finrank K (Vec K 10)=finrank K (Vec K 6 × Vec K 4) := by rw [finrank_prod,finrank_fin_fun,finrank_fin_fun,finrank_fin_fun]
  let C := LinearEquiv.ofBijective B ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mpr full,full⟩
  have geoG : geoForm 3 G := surjectiveQuotient_geoForm Q surQ geo (fun x ↦ eq ▸ eval_linearPullback Q x G)
  refine ⟨rank,G,Q,C,surQ,kerQ,eq,geoG,factors,fun x ↦ ?_⟩
  have orig := congrArg (eval (J x)) eqT
  rw [eval_linearPullback,restore] at orig
  exact orig.symm.trans (form (J x))

/-- Inverse image under a rational linear map commutes with the actual
coordinatewise Galois action on a geometric subspace. -/
theorem geometricPlaneAction_rationalPreimage {k : Type} [Field k] {n m : ℕ}
    (Q : Vec k n →ₗ[k] Vec k m) (σ : Alg k ≃ₐ[k] Alg k) (W : Submodule (Alg k) (Vec (Alg k) m)) :
    let T := (Q.toMatrix'.map (algebraMap k (Alg k))).mulVecLin
    geometricPlaneAction n σ (W.comap T)=(geometricPlaneAction m σ W).comap T := by
  intro T
  let A := Q.toMatrix'.map (algebraMap k (Alg k))
  have commute (τ : Alg k ≃ₐ[k] Alg k) (x : Vec (Alg k) n) : T (extendVec τ.toRingHom x)=extendVec τ.toRingHom (T x) := by
    have fixed : A.map τ.toRingHom=A := Matrix.ext fun i j ↦ τ.commutes _
    funext i
    exact (fixed ▸ τ.toRingHom.map_mulVec A x i).symm
  ext x
  change (x∈extendVec σ.toRingHom '' (W.comap T:Set (Vec (Alg k) n))) ↔ T x∈extendVec σ.toRingHom '' (W:Set (Vec (Alg k) m))
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact ⟨T v,hv,(commute σ v).symm⟩
  rintro ⟨y,hy,eq⟩
  refine ⟨extendVec σ.symm.toRingHom x,?_,funext fun i ↦ σ.apply_symm_apply (x i)⟩
  change T (extendVec σ.symm.toRingHom x)∈W
  rw [commute,←eq]
  rw [show extendVec σ.symm.toRingHom (extendVec σ.toRingHom y)=y from
    funext fun i ↦ σ.symm_apply_apply (y i)]
  exact hy

end DimensionGrowth
