/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourMarkedRows
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourRuledSupport
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourRuledCentre
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourRulingDirections
import all DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourGenericGeometry
import all DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourCentreTopDirections
import all DimensionGrowth.Proofs.ExponentialSums.PolynomialPhases.TopPhaseLevelComponents
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectedSpecialBoundary
import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.FiniteRowSums
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages

/-! Geometric strata for the ruled conic on both original marked endpoints.
Each three-dimensional top component is tested on its own dense intersection
with the retained pair. Either its regular-centre part has dimension three,
or its marked-plane part supplies the four twist directions. -/
public noncomputable section
open Matrix Module MvPolynomial Submodule
namespace DimensionGrowth.PlaneConicFour

set_option maxHeartbeats 700000 in
/-- The ruled determinant pencil, combined with the three marked-plane
supports, gives the geometric input to the seven `Claim.fourierSupport` Fourier strata. -/
theorem ruledMarkedStrata : RuledMarkedStrata := by
  intro n b
  obtain ⟨r,regular⟩ := ruledPencilSupports
  obtain ⟨s,centres⟩ := onPlaneCentre_supports 8
  obtain ⟨a,planeComplex⟩ := onPlaneCentre_complexity 8 b
  obtain ⟨_,complement⟩ := constructibleComplement_bound 6 a
  refine ⟨r+s+s,0,?_⟩
  intro k _ _ _ _ F data nongeneric
  let K := Alg k
  let E := data.endpoint
  let ind := data.independent
  let J := data.plane
  let A := data.conic
  let M := endpointNormalForms E ind
  obtain ⟨e,N,onto,live,outputs,plane,off⟩ := data.projectedFrame
  obtain ⟨P,R,head,out⟩ := nongenericRuledFrame M e A data.symmetric data.rank N onto outputs nongeneric
  have mark (x : Vec K 4) : (P x) 0=0 ↔ x∈J.range := by rw [head];exact plane x
  obtain ⟨V,W,cV,cW,dV,dW,hit⟩ := regular K M P R out
  obtain ⟨S,T,U,cS,cT,cU,dS,dT,dU,special,centre⟩ := centres k E ind e A N onto outputs off
  obtain ⟨_,d,_,ker⟩ := projectionKernel N onto
  have rk : 1≤A.rank := (by decide : 1≤2).trans data.rank
  have nonzero := conicLevel_nonzero A data.symmetric rk
  have size : complexity E.openSet b := data.admissible.1
  refine ⟨V∪S,(W∪T)∪U,U,(complexity_union_add cV cS).enlarge (by omega),
    complexity_union_add (complexity_union_add cW cT) cU,cU.enlarge (by omega),
    codimAtLeast_union dV dS,codimAtLeast_union (codimAtLeast_union dW dT)
      (codim_subset Set.Subset.rfl dU (by decide)),dU,?_⟩
  intro p v D z B
  let Z := onPlaneCentre E ind e p v
  obtain ⟨j,cD⟩ := retained_constructible E M size p v
  have cZ := planeComplex k E ind e size p v
  have cOff : ∃ t,complexity (D \ Z) t := ⟨_,cD.inter (complement K Z cZ)⟩
  have kept (x) (hx : x∈D \ Z) : (back x 0+back x 1) • front x+back x 1 • p∉J.range := by
    intro inPlane
    obtain ⟨inc,ends⟩ := hx.1
    exact hx.2 ⟨⟨⟨inc.1,inc.2.2.2⟩,ends⟩,(plane _).mpr inPlane⟩
  obtain ⟨capR,pencil⟩ := ruledRegularCentrePencil M P R J mark out p v (D \ Z) cOff
    (fun _ h ↦ h.1.1) kept
  have lowR (away : z∉V) : dimAtMost (D \ Z) 2 := by
    by_contra failure
    exact away (hit p v (pencil (affineDim_ge_succ_of_not_dimAtMost _ failure))).1
  have capZ := onPlaneCentre_dimensions E ind e A data.symmetric rk N outputs off live b size p v
  have cover : D⊆(D \ Z)∪Z := by
    intro x hx
    by_cases on : x∈Z
    · exact Or.inr on
    · exact Or.inl ⟨hx,on⟩
  have missing (away : z∉U) (x) (hx : x∈Z) : endpointOutputValue E p∉K ∙ conicAxis N :=
    fun proportional ↦ away ((centre p v x hx).2 proportional)
  refine ⟨dimAtMost_subset cover (dimAtMost_union
    (dimAtMost_of_affineDim_le _ ((affineDim_le_of_dimAtMost capR).trans (by decide))) capZ.1),?_,?_,?_,?_⟩
  · intro away
    have empty : Z=∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ away (Or.inr (centre p v x hx).1)
    exact dimAtMost_subset cover (dimAtMost_union (lowR (fun h ↦ away (Or.inl h))) (Or.inl empty))
  · intro away
    rcases Z.eq_empty_or_nonempty with empty|⟨x,hx⟩
    · exact dimAtMost_subset cover (dimAtMost_union capR (Or.inl empty))
    · exact dimAtMost_subset cover (dimAtMost_union capR (capZ.2 (missing away x hx)))
  · intro away large C top
    let Y := D∩C
    have ideal : vanishingIdeal K Y=vanishingIdeal K C := topIntersection_ideal large top
    have dense : affineDim Y=3 := by rw [affineDim,ideal];exact top.2.2.1
    obtain ⟨_,cC⟩ := zeroLocus_complexity (vanishingIdeal K C)
    have cY := cD.inter (top.1 ▸ cC)
    have same : topComponent Y C 3 :=
      ⟨top.1,top.2.1,top.2.2.1,by rw [ideal,show zeroLocus K (vanishingIdeal K C)=C from top.1]⟩
    by_cases small : dimAtMost (Y \ Z) 2
    · have point : Z.Nonempty := by
        by_contra! empty
        have bad : affineDim Y≤2 := affineDim_le_of_dimAtMost (by simpa [empty] using small : dimAtMost Y 2)
        rw [dense] at bad
        exact (by decide : ¬(3:WithBot ℕ∞)≤2) bad
      obtain ⟨x,hx⟩ := point
      have ordinary (t : K) : v+t • endpointOutputValue E p≠0 :=
        fun zero ↦ away (Or.inl (Or.inr (special p v t zero)))
      exact (fixedCentre_topDirections E ind e A N nonzero live outputs off p v size Y C ⟨_,cY⟩ dense same small
        (missing (fun h ↦ away (Or.inr h)) x hx)).2 ordinary
    · let G := Y \ Z
      have gLarge : 3≤affineDim G := affineDim_ge_succ_of_not_dimAtMost G small
      have part : G⊆D \ Z := fun _ h ↦ ⟨h.1.1,h.2⟩
      obtain ⟨px,ruling⟩ := (hit p v (pencil (gLarge.trans (affineDim_mono part)))).2
        (fun h ↦ away (Or.inl (Or.inl h)))
      have dir := ruledRuling_fourDirections M P R out p v px ruling G
        ⟨_,cY.inter (complement K Z cZ)⟩ gLarge (fun _ h ↦ h.1.1.1) (by
          intro u hu t
          have both := hu.1.1.2
          have left : (P (front u)) 0≠0 := head _ ▸ off _ both.1
          have right : (P (front u+p)) 0≠0 := head _ ▸ off _ both.2
          have active : (P ((back u 0+back u 1) • front u+back u 1 • p)) 0≠0 :=
            fun hz ↦ kept u (part hu) ((mark _).mp hz)
          rw [map_add,Pi.add_apply] at right
          rw [map_add,map_smul,map_smul,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul] at active
          exact ⟨left,right,fun zero ↦ active (by change _=0 at zero ⊢;linear_combination zero)⟩)
      exact dir.trans (Submodule.finrank_mono (coefficientDirections_le (LinePoint.pairCoefficients M p)
        (show G⊆C from fun _ h ↦ h.1.2)))
  · intro large C top
    exact (freeCentre_topDirections E ind e A data.symmetric rk N d ker outputs off live size p v D C
      ⟨j,cD⟩ large top capR).2

end DimensionGrowth.PlaneConicFour
