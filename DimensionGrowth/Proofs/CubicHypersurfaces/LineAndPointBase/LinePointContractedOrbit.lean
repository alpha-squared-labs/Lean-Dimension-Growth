/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointContractedMaskGeometry
public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointPolarOrbit
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointPlaneOrbitOpen
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagQuotient
import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.ConstructibleOperations
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLinePolarMaskOrbit
import all DimensionGrowth.Proofs.CubicHypersurfaces.BinarySystems.SquareOutputs.SquareOutputFlagDescent
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Both deletion hyperplanes descend as bounded orbits on the original
cubic. The optional second orbit is attached to the linear span of the
common zeros of all first polars from the coefficient space. -/
public noncomputable section
open Module Matrix MvPolynomial Submodule
namespace DimensionGrowth.LinePoint
variable {k : Type} [Field k] [NeZero (2:Alg k)] {n : ℕ}
local notation "Ω" => Alg k

/-- Galois transports the full preimage of the zero fibre by conjugating
the coefficient-space polar equations, including the projective exterior point. -/
theorem zeroSpanOrbit (E : Endpoint k n 4 4) (ind : LinearIndependent Ω E.H) (cod : singularCodim E.F 3)
    (U : Submodule Ω (Vec Ω 4)) (two : finrank Ω U=2) (line : linearPoints U⊆(endpointNormalForms E ind).base)
    (fin : ((endpointNormalForms E ind).base \ linearPoints U).Finite) (R : Submodule Ω (Vec Ω 4))
    (sub : U≤R) (rank : finrank Ω R=3) (sp : R=span Ω ((endpointNormalForms E ind).fiber 0)) :
    let P := R.comap (endpointNormalProjection E)
    ∃ planes : Finset (Submodule Ω (Vec Ω n)),planes.card≤3*2^n ∧
      (∀ W,W∈planes ↔ ∃ σ : Ω ≃ₐ[k] Ω,geometricPlaneAction n σ P=W) ∧
      ∀ W∈planes,finrank Ω W+1=n ∧ geometricEndpointFreePlane E≤W := by
  intro P
  let N := endpointNormalProjection E
  let M := endpointNormalForms E ind
  let S := geometricEndpointFreePlane E
  let Z := N ⁻¹' M.fiber 0
  have onto : Function.Surjective N := fun x ↦ ⟨E.frame.symm (0,x),congrArg Prod.snd (E.frame.apply_symm_apply _)⟩
  have dim := quotientComap_finrank N onto R
  have sum := N.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,finrank_fin_fun,finrank_fin_fun] at sum
  have eqP : P=span Ω Z := by
    change R.comap N=span Ω (N ⁻¹' M.fiber 0)
    rw [sp,Submodule.span_preimage_eq ⟨0,M.quadraticValue_origin⟩ (fun z _ ↦ onto z)]
  apply endpointComponentPlaneOrbit E ind (by decide) cod P 1 (by change finrank Ω R+finrank Ω N.ker=finrank Ω P at dim;omega)
  · intro σ fixed
    apply Submodule.eq_of_le_of_finrank_eq _ (geometricPlaneAction_finrank σ P)
    rw [eqP,geometricPlaneAction_span]
    apply span_le.mpr
    rintro _ ⟨v,hv,rfl⟩
    apply subset_span
    apply (freePolar_zero_iff M E.frame.toLinearMap E.frame.surjective E.eqn _).mpr
    intro a ha
    have ac : a∈geometricPlaneAction n σ S := fixed.symm ▸ ha
    obtain ⟨b,hb,rfl⟩ := ac
    have vanish := (freePolar_zero_iff M E.frame.toLinearMap E.frame.surjective E.eqn v).mp hv b hb
    exact (conjugatePolar_eval σ E.F b v).trans ((congrArg σ vanish).trans σ.map_zero)
  · intro σ
    exact Submodule.map_le_iff_le_comap.mp ((conjugateFreeProjects E ind U two line fin σ).trans sub)

/-- Geometric coordinates retained by the descended endpoint. The two
orbits refer to this frame and this normal projection. -/
@[expose] def contractedMark (M : NormalForms Ω 4 4) (U : Submodule Ω (Vec Ω 4))
    (E : Endpoint k 8 4 4) (planes : Finset (Submodule Ω (Vec Ω 8))) : Prop :=
  ∃ (J : Vec Ω 3 →ₗ[Ω] Vec Ω 4) (v : Vec Ω 3) (R : Submodule Ω (Vec Ω 4)),
    Function.Injective J ∧ v≠0 ∧ (∀ i,∃ c : Ω,∀ z,eval (J z) (M.outputs i)=c*(v ⬝ᵥ z)^2) ∧
    (∀ z,J z∈U ↔ v ⬝ᵥ z=0) ∧ U≤J.range ∧ U≤R ∧ finrank Ω R=3 ∧
    (R=J.range ∧ ¬(M.base \ linearPoints U).Nonempty ∨ R=span Ω (M.fiber 0)) ∧
    (∀ z,z∈J.range ↔ (jacobian M.outputs z).rank≤2) ∧ (∀ z∈E.normalOpen,z∉J.range ∧ z∉R) ∧
    (∀ w,{z | z∉J.range ∧ z∉R ∧ M.mapValue z=w}.Finite) ∧
    ∀ W∈planes,∃ σ : Ω ≃ₐ[k] Ω,
      geometricPlaneAction 8 σ (J.range.comap (endpointNormalProjection E))=W ∨
      geometricPlaneAction 8 σ (R.comap (endpointNormalProjection E))=W

/-- The open in the effective original coordinates is the complement
of at most twice the component bound many hyperplanes. Each contains the
original coefficient space, and all fibres retained on it are finite. -/
theorem contractedEndpoint : ∃ b : ℕ,∀ (k : Type) [Field k] [NeZero (2:Alg k)] (F : Poly k 8)
    (M : NormalForms (Alg k) 4 4) (e : Vec (Alg k) 8 ≃ₗ[Alg k] Vec (Alg k) 4 × Vec (Alg k) 4),
    (∀ x,eval x (geometric F)=dot (e x).1 (M.mapValue (e x).2)+eval (e x).2 M.residual) →
    singularCodim F 3 → M.genericallyFinite → ∀ (U : Submodule (Alg k) (Vec (Alg k) 4)),finrank (Alg k) U=2 →
    linearPoints U⊆M.base → (M.base \ linearPoints U).Finite → ∀ y≠0,2≤affineDim (M.fiber y) →
    ∃ (E : Endpoint k 8 4 4) (planes : Finset (Submodule (Alg k) (Vec (Alg k) 8))),E.F=F ∧ E.frame=e ∧ E.H=M.outputs ∧
      E.G=M.residual ∧ complexity E.openSet b ∧ complexity E.normalOpen b ∧ planes.card≤2*(3*2^8) ∧
      (∀ W∈planes,finrank (Alg k) W=7 ∧ geometricEndpointFreePlane E≤W) ∧
      (∀ z,z∈E.openSetᶜ ↔ ∃ W∈planes,z∈W) ∧ (∀ w,{z∈E.normalOpen | M.mapValue z=w}.Finite) ∧
      contractedMark M U E planes := by
  classical
  obtain ⟨b,build⟩ := endpointOfPlaneOrbitOfCodimension 8 4 1
  refine ⟨(4+b)+(4+b)+(4+b)*(4+b),?_⟩
  intro k _ _ F M e evalF cod gen U two line fin y ny surface
  let K := Alg k
  let T : Endpoint k 8 4 4 := ⟨F,Set.univ,Set.univ,e,M.outputs,M.quadratic,M.residual,M.cubic,
    fun _ ↦ Iff.rfl,fun _ _ ↦ Iff.rfl,evalF⟩
  let D := endpointNormalProjection T
  obtain ⟨J,A,R,inj,sym,plane,subJ,subR,rankR,which,⟨v,nv,eqA,roots⟩,low,levels⟩ :=
    contractedMaskGeometry M gen U two line fin y ny surface
  obtain ⟨S,hS,orbS,propsS⟩ := PlaneConicFour.markedOrbit T M.independent cod J A inj sym plane
  have same : endpointNormalForms T M.independent=M := by cases M;rfl
  have orbit : ∃ V : Finset (Submodule K (Vec K 8)),V.card≤3*2^8 ∧
      (∀ W,W∈V ↔ ∃ σ : K ≃ₐ[k] K,geometricPlaneAction 8 σ (R.comap D)=W) ∧
      ∀ W∈V,finrank K W+1=8 ∧ geometricEndpointFreePlane T≤W := by
    rcases which with ⟨rfl,_⟩|sp
    · exact ⟨S,hS,orbS,propsS⟩
    exact zeroSpanOrbit T M.independent cod U two (by rw [same];exact line) (by rw [same];exact fin) R subR rankR (by rw [same];exact sp)
  obtain ⟨V,hV,orbV,propsV⟩ := orbit
  obtain ⟨E,_,ee,_,_,cx,nx,offS,_,_,coverS⟩ := build k F M e evalF _ S hS orbS propsS
  obtain ⟨G,_,ge,_,_,cy,nz,offV,_,_,coverV⟩ := build k F M e evalF _ V hV orbV propsV
  let L : Endpoint k 8 4 4 := ⟨F,E.openSet∩G.openSet,E.normalOpen∩G.normalOpen,e,M.outputs,M.quadratic,M.residual,M.cubic,
    fun x ↦ by simpa only [Set.mem_inter_iff,ee,ge] using and_congr (E.open_eq x) (G.open_eq x),
    fun σ x ↦ and_congr (E.descent σ x) (G.descent σ x),evalF⟩
  have off (z : Vec K 4) (openZ : z∈L.normalOpen) : z∉J.range ∧ z∉R := by
    have id : D (e.symm (0,z))=z := congrArg Prod.snd (e.apply_symm_apply _)
    exact ⟨fun h ↦ offS z openZ.1 (show D (e.symm (0,z))∈J.range from by rw [id];exact h),
      fun h ↦ offV z openZ.2 (show D (e.symm (0,z))∈R from by rw [id];exact h)⟩
  refine ⟨L,S∪V,rfl,rfl,rfl,rfl,(cx.enlarge (show b≤4+b by omega)).inter (cy.enlarge (show b≤4+b by omega)),nx.inter nz,
    (Finset.card_union_le S V).trans (by omega),?_,?_,?_,?_⟩
  · intro W hW
    have h := (Finset.mem_union.mp hW).elim (propsS W) (propsV W)
    exact ⟨by omega,h.2⟩
  · intro z
    change ¬(z∈E.openSet ∧ z∈G.openSet) ↔ _
    rw [not_and_or,show (z∉E.openSet) ↔ _ from coverS z,show (z∉G.openSet) ↔ _ from coverV z]
    simp only [Finset.mem_union,or_and_right,exists_or]
  · intro w
    apply (levels w).subset
    rintro z ⟨inside,val⟩
    exact ⟨(off z inside).1,(off z inside).2,val⟩
  · refine ⟨J,v,R,inj,nv,?_,roots,subJ,subR,rankR,which,low,off,levels,?_⟩
    · intro i
      obtain ⟨c,h⟩ := plane i
      exact ⟨c,by simpa only [eqA,squareQuad] using h⟩
    · intro W hW
      rcases Finset.mem_union.mp hW with first|second
      · obtain ⟨σ,hσ⟩ := (orbS W).mp first
        exact ⟨σ,Or.inl hσ⟩
      · obtain ⟨σ,hσ⟩ := (orbV W).mp second
        exact ⟨σ,Or.inr hσ⟩

end DimensionGrowth.LinePoint
