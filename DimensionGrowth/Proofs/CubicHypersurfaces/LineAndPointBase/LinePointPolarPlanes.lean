/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointBaseRays
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.IncidenceGeometry.EndpointConjugateNormalRank
public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointSmallBase
import DimensionGrowth.Proofs.AlgebraicGeometry.DeterminantalVarieties.SegreVarieties.SegreSkewLineModel
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.Flags.PositiveFlagQuotient
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLineShiftRanks
import all DimensionGrowth.Proofs.CubicHypersurfaces.SingleLineBase.GenericFibres.SingleLinePolarMaskOrbit

/-! The base-line plane of `Claim.lineAndIsolatedPoints` is intrinsic to the free-space polar
equations, even though their common zeros contain isolated normal rays. -/
public noncomputable section
open Module MvPolynomial Matrix Submodule
namespace DimensionGrowth.LinePoint
variable {k : Type} [Field k] [NeZero (2:Alg k)] {n f : ℕ}
local notation "Ω" => Alg k

/-- Every conjugate of the free space projects to the distinguished
base line. An outside ray would have to contain the rank-two image
of the differential on that line in one output dimension. -/
theorem conjugateFreeProjects (E : Endpoint k n f 4) (ind : LinearIndependent Ω E.H)
    (U : Submodule Ω (Vec Ω 4)) (two : finrank Ω U=2)
    (line : linearPoints U⊆(endpointNormalForms E ind).base)
    (fin : ((endpointNormalForms E ind).base \ linearPoints U).Finite) (σ : Ω ≃ₐ[k] Ω) :
    (geometricPlaneAction n σ (geometricEndpointFreePlane E)).map (endpointNormalProjection E)≤U := by
  let M := endpointNormalForms E ind
  let Z := (geometricPlaneAction n σ (geometricEndpointFreePlane E)).map (endpointNormalProjection E)
  have roots (x) (hx : x∈Z) : M.mapValue x=0 := by
    obtain ⟨v,hv,rfl⟩ := hx
    exact funext (endpointConjugate_normalZero E (NeZero.ne _) σ v hv)
  rcases zeroSubspace M U Z fin roots with good|low
  · exact good
  obtain ⟨J,rank,variation⟩ := endpointConjugate_variationRank E (NeZero.ne _) σ
  intro p hp
  by_contra out
  let D := (jacobian M.outputs p).mulVecLin.comp U.subtype
  have inject : Function.Injective D := lineAndPoints_isolatedDifferential M U two line fin out (roots p hp)
  have incl : D.range≤J := by
    rintro _ ⟨u,rfl⟩
    have on := quaternaryBaseLine_values M U line u u.property
    have eq := M.value_add_on_base p u on
    have h := variation p hp u
    change M.mapValue ((u : Vec Ω 4)+p)-M.mapValue u∈J at h
    rw [add_comm (u : Vec Ω 4),eq,roots p hp,on,zero_add,sub_zero] at h
    exact h
  have bound := Submodule.finrank_mono incl
  rw [LinearMap.finrank_range_of_inj inject,two] at bound
  exact (by decide : ¬2≤1) (bound.trans (rank.trans low))

omit [NeZero (2:Ω)] in
/-- The only codimension-two linear space on which all polars in the
free directions vanish is the preimage of the actual base line. -/
theorem uniquePolarPlane (E : Endpoint k n f 4) (ind : LinearIndependent Ω E.H)
    (U : Submodule Ω (Vec Ω 4)) (two : finrank Ω U=2)
    (fin : ((endpointNormalForms E ind).base \ linearPoints U).Finite)
    (W : Submodule Ω (Vec Ω n)) (dim : finrank Ω W+2=n)
    (polars : ∀ x∈W,∀ h∈geometricEndpointFreePlane E,eval x (polar (geometric E.F) h)=0) :
    W=U.comap (endpointNormalProjection E) := by
  let N := endpointNormalProjection E
  let M := endpointNormalForms E ind
  have onto : Function.Surjective N := fun x ↦ ⟨E.frame.symm (0,x),congrArg Prod.snd (E.frame.apply_symm_apply _)⟩
  let Z := W.map N
  have roots (p) (hp : p∈Z) : M.mapValue p=0 := by
    obtain ⟨x,hx,rfl⟩ := hp
    exact (freePolar_zero_iff M E.frame.toLinearMap E.frame.surjective E.eqn x).mpr (polars x hx)
  have space : n=f+4 := by simpa only [finrank_prod,finrank_fin_fun] using E.frame.finrank_eq
  have dk : finrank Ω N.ker=f := endpointFramePlane_finrank E.frame
  have full := quotientComap_finrank N onto U
  rw [two,dk] at full
  rcases zeroSubspace M U Z fin roots with inside|low
  · apply Submodule.eq_of_le_of_finrank_eq ((Submodule.map_le_iff_le_comap).mp inside)
    omega
  have within : W≤Z.comap N := (Submodule.map_le_iff_le_comap).mp le_rfl
  have small := Submodule.finrank_mono within
  rw [←quotientComap_finrank N onto Z,dk] at small
  omega

end DimensionGrowth.LinePoint
