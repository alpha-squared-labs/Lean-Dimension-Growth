/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineConjugateMask
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLinePolarMaskOrbit
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointPlaneOrbitOpen
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointGaloisHull
import DimensionGrowth.Proofs.Algebra.LinearAlgebra.LinearSubspaceComponents
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.QuadricFlagGalois
import all DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputFlagDescent
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.TernarySystems.FourOutputs.FourTernarySectionHessian
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Hyperplanes.TangentCubicPlanes
import DimensionGrowth.Proofs.CubicHypersurfaces.QuadraticSystems.QuaternaryModels.QuaternaryEndpointModels

/-! The orbit of the polar deletion plane for any single-line system whose
free coefficient plane has the dimension of the singular cone. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.SingleLineCubicScroll
variable {k : Type} [Field k] {n f : ℕ}

/-- The finite Galois orbit of the actual base-line preimage consists
of codimension-two planes containing the original free space. Its
cardinality counts distinct planes over the algebraic closure. -/
theorem polarMaskOrbit [NeZero (2:Alg k)] (F : Poly k n) (hom : F.IsHomogeneous 3)
    (M : NormalForms (Alg k) 4 f) (hf : 1≤f) (L : Vec (Alg k) n →ₗ[Alg k] Vec (Alg k) f × Vec (Alg k) 4)
    (sur : Function.Surjective L) (values : ∀ x,eval x (geometric F)=dot (L x).1 (M.mapValue (L x).2)+eval (L x).2 M.residual)
    (line : singleLine M.base) (cod : singularCodim F 3) :
    let S := ((LinearMap.snd (Alg k) (Vec (Alg k) f) (Vec (Alg k) 4)).comp L).ker
    ∃ P : Submodule (Alg k) (Vec (Alg k) n),
      (∀ x,x∈P ↔ M.mapValue (L x).2=0) ∧
      ∃ planes : Finset (Submodule (Alg k) (Vec (Alg k) n)),planes.card≤3*2^n ∧
        (∀ W,W∈planes ↔ ∃ σ : Alg k ≃ₐ[k] Alg k,geometricPlaneAction n σ P=W) ∧
        ∀ W∈planes,finrank (Alg k) W+2=n ∧ S≤W ∧ (singularCone (geometric F)⊆(W:Set _)) := by
  classical
  intro S
  let K := Alg k
  let N := (LinearMap.snd K (Vec K f) (Vec K 4)).comp L
  have onto : Function.Surjective N := fun x ↦ by
    obtain ⟨v,hv⟩ := sur (0,x);exact ⟨v,congrArg Prod.snd hv⟩
  obtain ⟨U,rank,base⟩ := normalForms_singleLine_zeroFiber M line
  let P := U.comap N
  have mem (x) : x∈P ↔ M.mapValue (L x).2=0 := (Set.ext_iff.mp base _).symm
  obtain ⟨d,dim,ar⟩ := cod
  have size : f+4≤n := by simpa [finrank_prod] using LinearMap.finrank_le_finrank_of_surjective sur
  have rS := N.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at rS
  change 4+finrank K S=n at rS
  have dimS : finrank K S=n-4 := by omega
  have sing : (S:Set (Vec K n))⊆singularCone (geometric F) :=
    fun x hx ↦ M.singular_of_normalZero L values x hx
  have pos : finrank K S=(d-1)+1 := by omega
  have component : maxSingularComponent (geometric F) (S:Set _) :=
    ⟨⟨subspace_zeroLocus S,fun a x hx ↦ S.smul_mem a hx⟩,(subspaceIdeal_dimension S pos).1.2.1,
      sing,(subspace_affineDim S).trans ((congrArg (fun j : ℕ ↦ (j:WithBot ℕ∞)) (show finrank K S=d by omega)).trans dim.symm)⟩
  obtain ⟨finite,cap⟩ := cubic_maxSingularComponents_card (hom.map (algebraMap k K)) (by omega) dim (by omega)
  have dimP : finrank K P+2=n := by
    have r := quotientComap_finrank N onto U
    have rk := N.finrank_range_add_finrank_ker
    rw [rank] at r
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at rk
    change finrank K S=n-4 at dimS
    change 2+finrank K S=finrank K P at r
    omega
  let Aut := K ≃ₐ[k] K
  let A (σ : Aut) := geometricPlaneAction n σ S
  let B (σ : Aut) := geometricPlaneAction n σ P
  have conj (σ : Aut) (x : Vec K n) : x∈B σ ↔ ∀ h∈A σ,eval x (polar (geometric F) h)=0 := by
    let c := extendVec (n:=n) σ.toRingHom
    have ontoC : Function.Surjective c := fun x ↦ ⟨extendVec σ.symm.toRingHom x,funext fun i ↦ σ.apply_symm_apply _⟩
    obtain ⟨v,rfl⟩ := ontoC x
    have inj : Function.Injective c := fun x y eq ↦ funext fun i ↦ σ.injective (congrFun eq i)
    constructor
    · rintro ⟨u,hu,eq⟩ h ⟨w,hw,rfl⟩
      have uv : u=v := inj eq
      have zero := (freePolar_zero_iff M L sur values v).mp ((mem v).mp (uv ▸ hu)) w hw
      exact (conjugatePolar_eval σ F w v).trans ((congrArg σ zero).trans σ.map_zero)
    · intro all
      refine ⟨v,(mem v).mpr ((freePolar_zero_iff M L sur values v).mpr ?_),rfl⟩
      intro w hw
      apply σ.injective
      exact (conjugatePolar_eval σ F w v).symm.trans ((all (c w) ⟨w,hw,rfl⟩).trans σ.map_zero.symm)
  let T := Set.range A
  have maps : Set.MapsTo (fun V : Submodule K (Vec K n) ↦ (V:Set _)) T {C | maxSingularComponent (geometric F) C} := by
    rintro _ ⟨σ,rfl⟩
    exact maxSingularComponent_conjugate σ F component
  have tf : T.Finite := finite.of_injOn maps SetLike.coe_injective.injOn
  have tc := (Set.ncard_le_ncard_of_injOn _ maps SetLike.coe_injective.injOn finite).trans cap
  choose pick pick_eq using fun V : T ↦ V.property
  let planes := tf.toFinset.attach.image fun V ↦ B (pick ⟨V.val,tf.mem_toFinset.mp V.property⟩)
  have orbit (W) : W∈planes ↔ ∃ σ,B σ=W := by
    constructor
    · intro h
      obtain ⟨v,_,eq⟩ := Finset.mem_image.mp h
      exact ⟨_,eq⟩
    · rintro ⟨σ,rfl⟩
      let V : T := ⟨A σ,⟨σ,rfl⟩⟩
      let v : tf.toFinset := ⟨V,tf.mem_toFinset.mpr V.property⟩
      refine Finset.mem_image.mpr ⟨v,Finset.mem_attach _ _,?_⟩
      change B (pick V)=B σ
      ext z
      rw [conj,conj,show A (pick V)=A σ from pick_eq V]
  have limit : planes.card≤3*2^n := by
    apply Finset.card_image_le.trans
    simpa only [Finset.card_attach,←Set.ncard_eq_toFinset_card T tf] using tc
  refine ⟨P,mem,planes,limit,orbit,?_⟩
  intro W hw
  obtain ⟨σ,rfl⟩ := (orbit W).mp hw
  have contains : singularCone (geometric F)⊆(B σ : Set _) := by
    intro z hz
    apply (conj σ z).mpr
    intro h _
    rw [eval_polar_eq_dot_gradient,show gradientAt (geometric F) z=0 from funext hz.2]
    exact dotProduct_zero _
  exact ⟨(congrArg (·+2) (geometricPlaneAction_finrank σ P)).trans dimP,component.2.2.1.trans contains,contains⟩

/-- The constant bounding the complexity of the endpoint open is chosen
before the field or the geometric frame. The original deleted set is a
union of at most 3·2ⁿ conjugate linear spaces of codimension two. -/
theorem conjugateEndpoint (n f : ℕ) : ∃ b : ℕ,∀ (k : Type) [Field k] [NeZero (2:Alg k)]
    (F : Poly k n) (M : NormalForms (Alg k) 4 f) (e : Vec (Alg k) n ≃ₗ[Alg k] Vec (Alg k) f × Vec (Alg k) 4),
    F.IsHomogeneous 3 → 1≤f → (∀ x,eval x (geometric F)=dot (e x).1 (M.mapValue (e x).2)+eval (e x).2 M.residual) →
    singleLine M.base → singularCodim F 3 →
    ∃ A : Endpoint k n f 4,A.F=F ∧ A.frame=e ∧ A.H=M.outputs ∧ A.G=M.residual ∧ complexity A.openSet b ∧
      complexity A.normalOpen (4+b) ∧ (∀ u∈A.normalOpen,M.mapValue u≠0) ∧ codimAtLeast A.openSetᶜ 2 ∧
      complexity A.openSetᶜ (n+(3*2^n)*(n+(n+1)+1)) ∧
      ∃ planes : Finset (Submodule (Alg k) (Vec (Alg k) n)),planes.card≤3*2^n ∧
        (∀ x,x∈A.openSetᶜ ↔ ∃ W∈planes,x∈W) ∧ ∀ W∈planes,finrank (Alg k) W+2=n ∧ singularCone (geometric F)⊆(W:Set _) := by
  obtain ⟨b,build⟩ := endpointOfPlaneOrbit n f
  refine ⟨b,?_⟩
  intro k _ _ F M e hom hf val line cod
  obtain ⟨P,base,planes,card,orbit,props⟩ := polarMaskOrbit F hom M hf e.toLinearMap e.surjective val line cod
  obtain ⟨A,hF,he,hH,hG,mask,normal,out,codim,complex,union⟩ :=
    build k F M e val P planes card orbit (fun W hW ↦ ⟨(props W hW).1,(props W hW).2.1⟩)
  refine ⟨A,hF,he,hH,hG,mask,normal,?_,codim,complex,planes,card,union,
    fun W hW ↦ ⟨(props W hW).1,(props W hW).2.2⟩⟩
  intro u hu zero
  apply out u hu
  apply (base _).mpr
  change M.mapValue (e (e.symm (0,u))).2=0
  rwa [e.apply_symm_apply]

end DimensionGrowth.SingleLineCubicScroll
