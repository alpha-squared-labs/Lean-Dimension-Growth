/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreKernelHeight
import DimensionGrowth.Proofs.CubicHypersurfaces.Geometry.LinearComponents.TrilinearFreePlane
import DimensionGrowth.Proofs.QuadraticForms.Pencils.GeneralPencils.PencilEffectivePresentation
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.GeometricPositiveFlagQuotient
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Cones.QuotientConeCounts
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.EffectiveBaseChange
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryTernaryProjective
import all DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreSingleIncidence

/-! The four geometric Segre outputs determine a rational normal kernel.
Descend the free plane on the effective quotient, then take its preimage
in the original coordinates, including all vertex directions. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth

/-- Over a characteristic-zero field, the kernel of the four normal
coordinates descends for every homogeneous quaternary residual, even
when the two binary factors in the geometric model are conjugate. -/
theorem segreResidual_rationalKernelFrame {K : Type} [Field K] [CharZero K] {n : ℕ} {F : Poly K n}
    (rank : effective F=8) (G : Poly (Alg K) 4) (hom : G.IsHomogeneous 3)
    (form : presents (geometric F) (fun z : Vec (Alg K) 4 × Vec (Alg K) 4 ↦
      dot z.1 (segreFourValues z.2) + eval z.2 G)) :
    ∃ (U : Submodule K (Vec K n))
      (L : Vec (Alg K) n →ₗ[Alg K] (Vec (Alg K) 4 × Vec (Alg K) 4)), Function.Surjective L ∧
      (∀ x, eval x (geometric F)=dot (L x).1 (segreFourValues (L x).2) + eval (L x).2 G) ∧
      ∀ x, (L x).2=0 ↔ x∈baseSpace U := by
  obtain ⟨H,Q,onto,_,eq⟩ := effective_presentation_with_kernel F rank
  let T := (Q.toMatrix'.map (algebraMap K (Alg K))).mulVecLin
  have values (x) : eval x F=eval (Q x) H := eq ▸ eval_linearPullback Q x H
  have lift : geometric F=linearPullback T (geometric H) := eq ▸ linearPullback_baseChange _ Q H
  have full : effective (geometric H)=8 :=
    (effective_baseChange H).trans ((surjectiveQuotient_effective Q onto values).symm.trans rank)
  have size : finrank (Alg K) (Vec (Alg K) 4 × Vec (Alg K) 4)=8 := by simp [finrank_prod]
  have surT := geometricQuotient_surjective Q onto
  have valT (x) : eval x (geometric F)=eval (T x) (geometric H) := lift ▸ eval_linearPullback T x _
  obtain ⟨L,sur,model⟩ := (presents_effectiveQuotient_iff size T surT valT full _).mp form
  have inj : Function.Injective L := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show finrank (Alg K) (Vec (Alg K) 8) = _ by rw [finrank_fin_fun,size])).mpr sur
  let bij : Function.Bijective L := ⟨inj,sur⟩
  let frame := LinearEquiv.ofBijective L bij
  have frame_apply (x) : frame x=L x := LinearEquiv.ofBijective_apply L x
  have outputs (x : Vec (Alg K) 4) : (fun i ↦ eval x (segrePolynomial (Alg K) i)) = segreFourValues x :=
    funext (segrePolynomial_eval x)
  let E : Endpoint K 8 4 4 := {
    F := H
    openSet := Set.univ
    normalOpen := Set.univ
    frame := frame
    H := segrePolynomial (Alg K)
    quad := fun i ↦ by
      fin_cases i <;> exact (isHomogeneous_X _ _).mul (isHomogeneous_X _ _)
    G := G
    cubic := hom
    open_eq := fun _ ↦ Iff.rfl
    descent := fun _ _ ↦ Iff.rfl
    eqn := fun x ↦ by
      rw [outputs, frame_apply]
      exact model x }
  let V := geometricEndpointFreePlane E
  let W := planeFieldPoints K V
  have desc : baseSpace W=V := baseSpace_of_galoisStable V (fun σ ↦ by
    rw [←endpointAction_image]
    exact congrArg SetLike.coe (trilinear_freePlane_stable E outputs (by norm_num) σ))
  refine ⟨W.comap Q,L.comp T,sur.comp surT,fun x ↦ (valT x).trans (model (T x)),?_⟩
  intro x
  rw [baseSpace_quotientComap Q onto W,desc]
  change (L (T x)).2=0 ↔ (frame (T x)).2=0
  rw [frame_apply]

theorem segreResidual_rationalKernel {K : Type} [Field K] [CharZero K] {n : ℕ} {F : Poly K n}
    (rank : effective F=8) (G : Poly (Alg K) 4) (hom : G.IsHomogeneous 3)
    (form : presents (geometric F) (fun z : Vec (Alg K) 4 × Vec (Alg K) 4 ↦
      dot z.1 (segreFourValues z.2) + eval z.2 G)) :
    ∃ U : Submodule K (Vec K n), rationalSegreKernel F U := by
  obtain ⟨U,L,onto,values,ker⟩ := segreResidual_rationalKernelFrame rank G hom form
  exact ⟨U,L,G,onto,values,ker⟩

theorem binaryResidualSegre_rationalKernel {K : Type} [Field K] [CharZero K] {n : ℕ} {F : Poly K n}
    (rank : effective F=8) (model : binaryResidualSegre (geometric F)) :
    ∃ U : Submodule K (Vec K n), rationalSegreKernel F U := by
  obtain ⟨s,G,hom,L,sur,values⟩ := model
  let p := segreBinaryProjection (Alg K) s
  apply segreResidual_rationalKernel rank (linearPullback p G) (homogeneous_linearPullback p hom)
  exact ⟨L,sur,fun x ↦ (values x).trans (congrArg (_ + ·) (eval_linearPullback p (L x).2 G).symm)⟩

end DimensionGrowth
