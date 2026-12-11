/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.SixVariables.SixPolarPlanePairTests
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointPlaneFrame
import DimensionGrowth.Proofs.AlgebraicGeometry.Hypersurfaces.Singularities.SectionSingularLocus
import Mathlib.Algebra.MvPolynomial.Funext

/-! Good specialization of the two incident singular planes of `Claim.geometricSingularPlane` in
effective dimension ten. The first plane is the kernel of the four normal
coordinates of the very presentation for which generic finiteness is tested. -/
@[expose] public noncomputable section
open Module Matrix MvPolynomial NumberField
namespace DimensionGrowth.SixPolarBinaryModel
variable {k : Type} [Field k]

private def projectedPlane (F : Poly k 10) (T : Vec k 10 →ₗ[k] Vec k 4) : Prop :=
  ∃ V : Submodule k (Vec k 10),(V : Set _)⊆singularCone F ∧ finrank k V=6 ∧ finrank k (V.map T)=1

private def normalProjection (k : Type) [Field k] : Vec k 10 →ₗ[k] Vec k 4 :=
  (LinearMap.snd k _ _).comp (splitEndpointCoordinates k 6 4).toLinearMap

private theorem normalRows_rank (A : Matrix (Fin 10) (Fin 6) k) :
    (normalRows A).rank=finrank k (A.mulVecLin.range.map (normalProjection k)) := by
  rw [← finrank_range_mulVecLin,← LinearMap.range_comp]
  rfl

private theorem markedPlane_iff (P : Poly k 10) : MarkedPlane P ↔ projectedPlane P (normalProjection k) := by
  constructor
  · rintro ⟨A,full,one,sing⟩
    exact ⟨A.mulVecLin.range,fun _ ⟨x,h⟩ ↦ h ▸ sing x,(finrank_range_mulVecLin A).trans full,
      (normalRows_rank A).symm.trans one⟩
  · rintro ⟨V,sing,full,one⟩
    let b := Module.finBasisOfFinrankEq k V full
    let A : Matrix (Fin 10) (Fin 6) k := Matrix.of fun i j ↦ (b j).val i
    have ran : A.mulVecLin.range=V := by
      rw [A.range_mulVecLin,show A.col=V.subtype ∘ b from rfl,Set.range_comp,← Submodule.map_span,b.span_eq,
        Submodule.map_top,V.range_subtype]
    exact ⟨A,by rw [← finrank_range_mulVecLin,ran,full],by rw [normalRows_rank,ran,one],
      fun x ↦ sing (ran ▸ LinearMap.mem_range_self A.mulVecLin x)⟩

private theorem projectedPlane_iff_incident (F : Poly k 10) (T : Vec k 10 →ₗ[k] Vec k 4)
    (onto : Function.Surjective T) :
    projectedPlane F T ↔ ∃ V : Submodule k (Vec k 10),(V : Set _)⊆singularCone F ∧
      finrank k (T.ker⊓V : Submodule k (Vec k 10))=5 ∧ finrank k (T.ker⊔V : Submodule k (Vec k 10))=7 := by
  have dim := T.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at dim
  apply exists_congr
  intro V
  apply and_congr_right
  intro _
  have a := (T.domRestrict V).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,← V.finrank_map_subtype_eq,Submodule.map_comap_subtype,
    inf_comm V T.ker] at a
  have b := Submodule.finrank_sup_add_finrank_inf_eq T.ker V
  omega

private theorem moveProjected {F G : Poly k 10} {S T : Vec k 10 →ₗ[k] Vec k 4} (E : Vec k 10 ≃ₗ[k] Vec k 10)
    (coords : T.comp E.toLinearMap=S) (sing : ∀ x,x∈singularCone F → E x∈singularCone G) :
    projectedPlane F S → projectedPlane G T := by
  rintro ⟨V,h,full,one⟩
  exact ⟨V.map E.toLinearMap,fun _ ⟨x,hx,eq⟩ ↦ eq ▸ sing x (h hx),(E.finrank_map_eq V).trans full,
    by rw [← Submodule.map_comp,coords,one]⟩

private theorem singularInFrame (E : Vec k 10 ≃ₗ[k] Vec k 10) (P : Poly k 10) (x : Vec k 10) :
    x∈singularCone (linearPullback E.toLinearMap P) ↔ E x∈singularCone P := by
  rw [singular_linearPullback_iff]
  constructor
  · rintro ⟨zero,h⟩
    refine ⟨zero,fun i ↦ ?_⟩
    have hi := h (Pi.single i 1) ⟨_,E.apply_symm_apply _⟩
    simpa [dot,Pi.single_apply,gradientAt] using hi
  · rintro ⟨zero,h⟩
    exact ⟨zero,fun v _ ↦ by simp [dot,gradientAt,h]⟩

private theorem incidentInPresentation [Infinite k] (F : Poly k 10) (M : NormalForms k 4 6)
    (L : Vec k 10 →ₗ[k] (Vec k 6 × Vec k 4)) (onto : Function.Surjective L)
    (present : ∀ x,eval x F=dot (L x).1 (M.mapValue (L x).2)+eval (L x).2 M.residual) :
    (∃ V : Submodule k (Vec k 10),(V : Set _)⊆singularCone F ∧
      finrank k (((LinearMap.snd k _ _).comp L).ker⊓V : Submodule k (Vec k 10))=5 ∧
      finrank k (((LinearMap.snd k _ _).comp L).ker⊔V : Submodule k (Vec k 10))=7) ↔
      MarkedPlane (coordinateForm M.outputs M.residual) := by
  let e := splitEndpointCoordinates k 6 4
  let A := e.symm.toLinearMap.comp L
  have surj : Function.Surjective A := e.symm.surjective.comp onto
  let E := LinearEquiv.ofBijective A ⟨LinearMap.injective_iff_surjective.mpr surj,surj⟩
  have split (x : Vec k 10) : e (E x)=L x := e.apply_symm_apply _
  let T := (LinearMap.snd k _ _).comp L
  have ontoT : Function.Surjective T := by
    intro y
    obtain ⟨x,hx⟩ := onto (0,y)
    exact ⟨x,congrArg Prod.snd hx⟩
  have coords : (normalProjection k).comp E.toLinearMap=T := by
    apply LinearMap.ext
    intro x
    exact congrArg Prod.snd (split x)
  have inv : T.comp E.symm.toLinearMap=normalProjection k := by
    apply LinearMap.ext
    intro x
    have h := DFunLike.congr_fun coords (E.symm x)
    simpa only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.apply_symm_apply] using h.symm
  let P := coordinateForm M.outputs M.residual
  have eq : F=linearPullback E.toLinearMap P := by
    apply MvPolynomial.funext
    intro x
    rw [eval_linearPullback,show P=normalFramePolynomial (1 : Mat k 10) M.outputs M.residual from rfl,
      normalFramePolynomial_eval,Matrix.one_mulVec]
    change eval x F=dot (e (E x)).1 (M.mapValue (e (E x)).2)+eval (e (E x)).2 M.residual
    rw [split,present]
  have iffSing (x : Vec k 10) : x∈singularCone F ↔ E x∈singularCone P := eq ▸ singularInFrame E P x
  rw [← projectedPlane_iff_incident F T ontoT,markedPlane_iff]
  exact ⟨moveProjected E coords (fun x ↦ (iffSing x).mp),
    moveProjected E.symm inv (fun x h ↦ (iffSing _).mpr (by simpa using h))⟩

/-- Incidence in the original coordinates is equivalent to testing a
rank-one projection in the coordinates of the same normal system. -/
theorem planePairOver_iff_model [Infinite k] (F : Poly k 10) :
    PlanePairOver F ↔ ∃ M : NormalForms k 4 6,M.hasModel F ∧ M.genericallyFinite ∧
      MarkedPlane (coordinateForm M.outputs M.residual) := by
  constructor
  · rintro ⟨M,L,onto,present,gen,plane⟩
    exact ⟨M,⟨L,onto,present⟩,gen,(incidentInPresentation F M L onto present).mp plane⟩
  · rintro ⟨M,⟨L,onto,present⟩,gen,plane⟩
    exact ⟨M,L,onto,present,gen,(incidentInPresentation F M L onto present).mpr plane⟩

/-- The bounded exceptional ideal for the ten-coordinate `Claim.geometricSingularPlane` flag. -/
theorem geometricPlanePair_specialization (K : Type) [Field K] [NumberField K] :
    ∃ D : ℕ,∀ (F : Poly (𝓞 K) 10) (T : ℝ),2≤T → F.IsHomogeneous 3 →
      (∀ a,integralWidth (F.coeff a : K) T) →
      let F₀ := map (algebraMap (𝓞 K) K) F
      geoForm 3 F₀ → GeometricPlanePair F₀ →
      ∃ z : 𝓞 K,z≠0 ∧ ((Ideal.span {z}).absNorm : ℝ)≤T^D ∧
        ∀ (l : Type) [Field l] (ρ : 𝓞 K →+* l),ρ z≠0 →
          let G := map ρ F
          geoForm 3 G ∧ effective G=effective F₀ ∧ GeometricPlanePair G := by
  obtain ⟨D,cert⟩ := normalPresentation_systemCertificate K 10 4 6 _ planePair_systemTests
  refine ⟨D,?_⟩
  intro F T big hom width F₀ geo pair
  obtain ⟨M,model,gen,plane⟩ := (planePairOver_iff_model _).mp pair
  obtain ⟨z,nz,bound,good⟩ := cert F T big hom width geo M model
  refine ⟨z,nz,bound,?_⟩
  intro l _ ρ unit G
  obtain ⟨geoG,eff,N,nmodel,_,keep⟩ := good l ρ unit
  exact ⟨geoG,eff,(planePairOver_iff_model _).mpr ⟨N,nmodel,keep ⟨gen,plane⟩⟩⟩

end DimensionGrowth.SixPolarBinaryModel
