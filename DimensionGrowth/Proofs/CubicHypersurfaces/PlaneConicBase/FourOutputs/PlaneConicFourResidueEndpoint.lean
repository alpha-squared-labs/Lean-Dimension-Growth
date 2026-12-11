/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourPolarOrbit
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointPlaneOrbitOpen
public import DimensionGrowth.Proofs.AlgebraicGeometry.ParameterSpaces.Incidence.AdmissibleOpenPolynomial
import DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.CubicSections.SingleLineCubicScrollResidueRows
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.ResidueQuadricSpanQuotient
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagQuotient
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreSkewLineModel

/-! The original residue-field mask and the effective quotient in the count for a maximal linear
singular component. The chosen geometric hyperplane and all of its conjugates are removed for
every additive character. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.PlaneConicFour

/-- The actual conjugate deletion on the eight effective variables.
The returned orbit describes every removed hyperplane. -/
theorem markedEndpoint : ∃ b : ℕ,∀ (k : Type) [Field k] [NeZero (2:Alg k)] (F : Poly k 8),
    singularCodim F 3 → geomNormal F 4 4 (fun M ↦ M.vanishesOnPlaneConic 2 ∧ ¬containsPlane M.base) →
    ∃ (E : Endpoint k 8 4 4) (J : Vec (Alg k) 3 →ₗ[Alg k] Vec (Alg k) 4) (A : Mat (Alg k) 3),
      E.F=F ∧ ∃ ind : LinearIndependent (Alg k) E.H, ¬containsPlane (endpointNormalForms E ind).base ∧ Function.Injective J ∧ A.IsSymm ∧ 2≤A.rank ∧
      (∀ i,∃ c : Alg k,∀ x,eval (J x) (E.H i)=c*quad A x) ∧
      (∀ u∈E.normalOpen,u∉J.range) ∧ complexity E.normalOpen b ∧
      let P := J.range.comap (endpointNormalProjection E)
      admissibleOpen P E.openSet b ∧ ∃ planes : Finset (Submodule (Alg k) (Vec (Alg k) 8)),
        planes.card≤3*2^8 ∧ (∀ W,W∈planes ↔ ∃ σ : Alg k ≃ₐ[k] Alg k,geometricPlaneAction 8 σ P=W) ∧
        (∀ W∈planes,finrank (Alg k) W=7 ∧ geometricEndpointFreePlane E≤W) ∧
        ∀ z,z∈E.openSetᶜ ↔ ∃ W∈planes,z∈W := by
  obtain ⟨b,build⟩ := endpointOfPlaneOrbitOfCodimension 8 4 1
  refine ⟨max (4+b) (3*2^8),?_⟩
  rintro k _ _ F cod ⟨M,⟨L,onto,form⟩,⟨J,A,inj,sym,rk,restr⟩,noPlane⟩
  let K := Alg k
  have dims : finrank K (Vec K 8)=finrank K (Vec K 4 × Vec K 4) := by simp [finrank_prod]
  let e := LinearEquiv.ofBijective L ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims).mpr onto,onto⟩
  let T : Endpoint k 8 4 4 := ⟨F,Set.univ,Set.univ,e,M.outputs,M.quadratic,M.residual,M.cubic,
    fun _ ↦ Iff.rfl,fun _ _ ↦ Iff.rfl,form⟩
  let P := J.range.comap (endpointNormalProjection T)
  obtain ⟨planes,card,orbit,props⟩ := markedOrbit T M.independent cod J A inj sym restr
  obtain ⟨E,ef,ee,eh,_,size,normal,out,_,_,union⟩ :=
    build k F M e form P planes card orbit props
  have frame : endpointNormalProjection E=endpointNormalProjection T := by
    simp only [endpointNormalProjection,ee];rfl
  have free : geometricEndpointFreePlane E=geometricEndpointFreePlane T := congrArg LinearMap.ker frame
  have kill (u) (hu : u∈E.normalOpen) (hit : u∈J.range) : False := by
    apply out u hu
    change (e (e.symm (0,u))).2∈J.range
    rwa [e.apply_symm_apply]
  have ind : LinearIndependent (Alg k) E.H := eh ▸ M.independent
  have baseEq : (endpointNormalForms E ind).base=M.base := by
    ext x
    change (fun i ↦ eval x.rep (E.H i))=0 ↔ (fun i ↦ eval x.rep (M.outputs i))=0
    rw [eh]
  refine ⟨E,J,A,ef,ind,baseEq.symm ▸ noPlane,inj,sym,rk,eh ▸ restr,kill,normal.enlarge (le_max_left ..),?_⟩
  dsimp only
  rw [frame]
  have adm : admissibleOpen P E.openSet (max (4+b) (3*2^8)) := by
    have self : P∈planes := (orbit P).mpr ⟨AlgEquiv.refl,SetLike.coe_injective (Set.image_id _)⟩
    refine ⟨size.enlarge ((Nat.le_add_left b 4).trans (le_max_left ..)),
      planes.toList,Finset.mem_toList.mpr self,?_,?_,?_,E.descent⟩
    · rw [Finset.length_toList]
      exact card.trans (le_max_right ..)
    · exact fun W hW ↦ (props W (Finset.mem_toList.mp hW)).1
    · ext z
      have h : z∉E.openSet ↔ ∃ W∈planes,z∈W := union z
      simpa only [Set.mem_ofPred_eq,Finset.mem_toList,not_exists,not_and,not_not] using not_congr h
  refine ⟨adm,planes,card,orbit,?_,union⟩
  intro W hW
  obtain ⟨rank,contains⟩ := props W hW
  exact ⟨by omega,free ▸ contains⟩

/-- The original residue quotient and its geometric marked frame, fixed
before the two scalar parameters, the frequency and the character. -/
structure MarkedResidue {k : Type} [Field k] {n : ℕ} (F : Poly k n) (b : ℕ) where
  endpoint : Endpoint k 8 4 4
  quotient : Vec k n →ₗ[k] Vec k 8
  plane : Vec (Alg k) 3 →ₗ[Alg k] Vec (Alg k) 4
  conic : Mat (Alg k) 3
  onto : Function.Surjective quotient
  effective_eq : effective F=8
  equation : F=linearPullback quotient endpoint.F
  integral : geoForm 3 endpoint.F
  singular : singularCodim endpoint.F 3
  independent : LinearIndependent (Alg k) endpoint.H
  noPlane : ¬containsPlane (endpointNormalForms endpoint independent).base
  injective : Function.Injective plane
  symmetric : conic.IsSymm
  rank : 2≤conic.rank
  restriction : ∀ i,∃ c : Alg k,∀ x,eval (plane x) (endpoint.H i)=c*quad conic x
  off : ∀ u∈endpoint.normalOpen,u∉plane.range
  normal_complexity : complexity endpoint.normalOpen b
  admissible : admissibleOpen (plane.range.comap (endpointNormalProjection endpoint)) endpoint.openSet b

open EllipticArtinSchreier

/-- One quotient and one marked endpoint work for all single-transform
frequencies and all nontrivial characters of the original residue field. -/
theorem residueSingle (base : EtaleData) (ι : Coeff →+* ℂ)
    (orth : Claim.nonsplitOrthogonality (base.withGeometricRanks ι)) (n : ℕ) :
    ∃ (b p₀ : ℕ) (C : ℝ),0<C ∧ ∀ (k : Type) [Field k] [Fintype k] (F : Poly k n),
      p₀<ringChar k → geoForm 3 F → singularCodim F 3 → geomNormal F 4 4 (fun M ↦ M.vanishesOnPlaneConic 2 ∧ ¬containsPlane M.base) →
      ∃ data : MarkedResidue F b,∀ (ψ : AddChar k ℂ) (l : Vec k 8),ψ≠1 →
        ‖data.endpoint.original ψ 0 l false‖≤C*residueSize k^5 := by
  obtain ⟨b,mask⟩ := markedEndpoint
  obtain ⟨p,C,pos,estimate⟩ := planeConicFour_markedSingleTransform base ι orth b
  refine ⟨b,max 3 p,C,pos,?_⟩
  rintro k _ _ F high geo cod model
  have char : 3<ringChar k := (le_max_left ..).trans_lt high
  let : NeZero (2:Alg k) := ⟨by simpa only [map_ofNat] using
    (map_ne_zero (algebraMap k (Alg k))).mpr (Ring.two_ne_zero (by omega : ringChar k≠2))⟩
  obtain ⟨eff,G,L,sur,eq,geoG,shape⟩ := SingleLineCubicScroll.residueQuotient _ char geo cod model
  have codG := (singularCodim_surjectiveQuotient_of_pullback L sur eq 3).mp cod
  obtain ⟨E,J,A,ef,ind,noPlane,inj,sym,rk,restr,off,cx,adm,_⟩ := mask k G codG shape
  exact ⟨⟨E,L,J,A,sur,eff,ef ▸ eq,ef ▸ geoG,ef ▸ codG,ind,noPlane,inj,sym,rk,restr,off,cx,adm⟩,
    estimate k ((le_max_right ..).trans_lt high) E J A ind inj restr off adm.1 (admissibleOpen_complement_algebraic adm)⟩

end DimensionGrowth.PlaneConicFour
