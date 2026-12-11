/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourCentreTopDirections
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourCentreSupports
public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourRegularSupport
import DimensionGrowth.Proofs.CubicHypersurfaces.LineAndPointBase.LinePointGeometricMask
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.TraceIdentities.EndpointTwistFamily
import DimensionGrowth.Proofs.QuadraticForms.Geometry.Sections.TransverseQuadricIrreducibility
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ParametrizedImages
import DimensionGrowth.Proofs.ExponentialSums.FiniteFieldMoments.FiniteRowSums
import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourGenericLevels
import all DimensionGrowth.Proofs.QuadraticForms.ShiftCentres.LocalEstimates.QuadricOppositeBounds

/-! Geometric strata for the generically finite four-output conic in
the count for a maximal linear singular component. These give independent base and twist costs on the full
two-nonzero-endpoint incidence. -/
public noncomputable section
open Module Matrix MvPolynomial Submodule
namespace DimensionGrowth.PlaneConicFour

private theorem conicLevel_nonzero {K : Type} [Field K] [Infinite K] [NeZero (2:K)]
    (A : Mat K 3) (sym : A.IsSymm) (rank : 1≤A.rank) : ∃ x,quad A x≠0 := by
  by_contra! dead
  have zero : flagFrameQuadric A=0 :=
    MvPolynomial.funext fun x ↦ (flagFrameQuadric_eval A x).trans ((dead x).trans (map_zero _).symm)
  have eq := flagFrameQuadric_effective A sym
  rw [zero] at eq
  have derivatives : (fun i : Fin 3 ↦ pderiv i (0 : Poly K 3))=fun _ ↦ 0 := funext fun i ↦ map_zero (pderiv i)
  have d : effective (0 : Poly K 3)=0 := by
    dsimp only [effective]
    rw [derivatives]
    have bottom : Submodule.span K (Set.range (fun _ : Fin 3 ↦ (0 : Poly K 3)))=⊥ :=
      le_antisymm (Submodule.span_le.mpr (fun _ ⟨_,h⟩ ↦ h ▸ Submodule.zero_mem _)) bot_le
    rw [bottom,finrank_bot]
  omega

variable {k : Type} [Field k] {n : ℕ}
local notation "Ω" => Alg k

private theorem retained_constructible [NeZero (2:Ω)] (E : Endpoint k n 4 4)
    (M : NormalForms Ω 4 4) {b : ℕ} (size : complexity E.openSet b) (p v : Vec Ω 4) :
    ∃ r,complexity (LinePoint.retained E.normalOpen p (twoEndpointFiber M p v)) r := by
  obtain ⟨r,bound⟩ := LinePoint.maskedSize n 4 b
  obtain ⟨coeff,read⟩ := QuaternaryFiniteTwists.quadraticParameters M
  let z := Fin.append p v
  have eq := (LinePoint.frozenMask M E coeff read z).1
  rw [show front (n:=4) z=p from funext (Fin.append_left _ _),
    show back (m:=4) z=v from funext (Fin.append_right _ _)] at eq
  exact ⟨r,eq ▸ (LinePoint.maskedFamily k n 4 E.openSet).baseFibre_complexity (bound k E size) _⟩

/-- In the generically finite case the threefold and fourfold strata
cost two and six base conditions. A threefold top component has four
directions off a codimension-three part of the base, and a fourfold top
component always has five. -/
theorem genericRetainedGeometry (n b : ℕ) :
    ∃ c,∀ (k : Type) [Field k] [NeZero (2:Alg k)] (E : Endpoint k n 4 4)
      (ind : LinearIndependent (Alg k) E.H) (e : Vec (Alg k) 4 ≃ₗ[Alg k] Vec (Alg k) 4)
      (J : Vec (Alg k) 3 →ₗ[Alg k] Vec (Alg k) 4) (A : Mat (Alg k) 3)
      (N : Matrix (Fin 4) (Fin 5) (Alg k)),A.IsSymm → 1≤A.rank →
      Function.Injective J → (∀ i,∃ t : Alg k,∀ x,eval (J x) (E.H i)=t*quad A x) →
      Function.Injective Nᵀ.mulVecLin → conicAxis N≠0 →
      (∀ x,endpointOutputValue E (e x)=N.mulVecLin (planeConicFiveValues A x)) →
      (∀ x,(e.symm x) 0=0 ↔ x∈J.range) → (∀ x∈E.normalOpen,(e.symm x) 0≠0) →
      complexity E.openSet b →
      let M := endpointNormalForms E ind
      M.genericallyFinite →
      ∃ V W U : Set (Vec (Alg k) (4+4)),complexity V c ∧ complexity W c ∧ complexity U c ∧
        codimAtLeast V 2 ∧ codimAtLeast W 3 ∧ codimAtLeast U 6 ∧
        ∀ (p v : Vec (Alg k) 4),
          let D := LinePoint.retained E.normalOpen p (twoEndpointFiber M p v)
          let z := Fin.append p v
          let B := LinePoint.pairCoefficients M p
          dimAtMost D 4 ∧
          (z∉V → dimAtMost D 2) ∧ (z∉U → dimAtMost D 3) ∧
          (z∉W → affineDim D=3 → ∀ C,topComponent D C 3 → 4≤finrank (Alg k) (outputDirections B C)) ∧
          (affineDim D=4 → ∀ C,topComponent D C 4 → 5≤finrank (Alg k) (outputDirections B C)) := by
  obtain ⟨r,regular⟩ := markedRegularCentreSupport n
  obtain ⟨s,centres⟩ := onPlaneCentre_supports n
  obtain ⟨a,planeComplex⟩ := onPlaneCentre_complexity n b
  obtain ⟨_,complement⟩ := constructibleComplement_bound 6 a
  refine ⟨r+s+s,?_⟩
  intro k _ _ E ind e J A N sym rank inj restrict onto live outputs plane off size M gen
  let K := Alg k
  have axis (x : Vec K 4) (hx : x∈J.range) : endpointOutputValue E x∈K ∙ conicAxis N := by
    have head : (e.symm x) 0=0 := (plane x).mpr hx
    have read : e (Fin.cons 0 (Fin.tail (e.symm x)))=x :=
      (congrArg e (head ▸ Fin.cons_self_tail (e.symm x))).trans (e.apply_symm_apply x)
    rw [←read,outputs,complete_onPlane,map_smul,conicAxis]
    exact (K ∙ conicAxis N).smul_mem _ (Submodule.mem_span_singleton_self _)
  obtain ⟨R,cR,dR,reg⟩ := regular k E ind J A inj restrict (conicAxis N) axis gen
  obtain ⟨S,T,U,cS,cT,cU,dS,dT,dU,special,centre⟩ := centres k E ind e A N onto outputs off
  obtain ⟨_,d,_,ker⟩ := projectionKernel N onto
  have nonzero := conicLevel_nonzero A sym rank
  refine ⟨R∪S,(R∪T)∪U,(U : Set (Vec K (4+4))),
    (complexity_union_add cR cS).enlarge (by omega),
    (complexity_union_add (complexity_union_add cR cT) cU),
    cU.enlarge (by omega),codimAtLeast_union (codim_subset Set.Subset.rfl dR (by decide)) dS,
    codimAtLeast_union (codimAtLeast_union dR dT) (codim_subset Set.Subset.rfl dU (by decide)),dU,?_⟩
  intro p v D z B
  let Z := onPlaneCentre E ind e p v
  obtain ⟨j,cD⟩ := retained_constructible E M size p v
  have cZ := planeComplex k E ind e size p v
  have cOff : ∃ t,complexity (D \ Z) t := ⟨_,cD.inter (complement K Z cZ)⟩
  have kept (x) (hx : x∈D \ Z) : (back x 0+back x 1) • front x+back x 1 • p∉J.range := by
    intro inPlane
    obtain ⟨inc,ends⟩ := hx.1
    apply hx.2
    exact ⟨⟨⟨inc.1,inc.2.2.2⟩,ends⟩,(plane _).mpr inPlane⟩
  obtain ⟨capR,lowR⟩ := reg p v (D \ Z) cOff (fun _ h ↦ h.1.1) kept
  have capZ := onPlaneCentre_dimensions E ind e A sym rank N outputs off live b size p v
  have cover : D⊆(D \ Z)∪Z := by
    intro x hx
    by_cases on : x∈Z
    · exact Or.inr on
    · exact Or.inl ⟨hx,on⟩
  have missing (away : z∉U) (x) (hx : x∈Z) : endpointOutputValue E p∉K ∙ conicAxis N :=
    fun proportional ↦ away ((centre p v x hx).2 proportional)
  have topLow (away : z∉R) (large : affineDim D=3) : Z.Nonempty := by
    by_contra! empty
    have low := affineDim_le_of_dimAtMost (dimAtMost_subset cover (dimAtMost_union (lowR away) (Or.inl empty)))
    rw [large] at low
    exact (by decide : ¬(3:WithBot ℕ∞)≤2) low
  refine ⟨dimAtMost_subset cover (dimAtMost_union
    (dimAtMost_of_affineDim_le _ ((affineDim_le_of_dimAtMost capR).trans (by decide))) capZ.1),?_,?_,?_,?_⟩
  · intro away
    have empty : Z=∅ := Set.eq_empty_iff_forall_notMem.mpr
      fun x hx ↦ away (Or.inr (centre p v x hx).1)
    exact dimAtMost_subset cover (dimAtMost_union (lowR (fun h ↦ away (Or.inl h))) (Or.inl empty))
  · intro away
    rcases Z.eq_empty_or_nonempty with empty|⟨x,hx⟩
    · exact dimAtMost_subset cover (dimAtMost_union capR (Or.inl empty))
    · exact dimAtMost_subset cover (dimAtMost_union capR (capZ.2 (missing away x hx)))
  · intro away large C top
    have offR : z∉R := fun h ↦ away (Or.inl (Or.inl h))
    obtain ⟨x,hx⟩ := topLow offR large
    have transverse := missing (fun h ↦ away (Or.inr h)) x hx
    have ordinary (t : K) : v+t • endpointOutputValue E p≠0 :=
      fun zero ↦ away (Or.inl (Or.inr (special p v t zero)))
    exact (fixedCentre_topDirections E ind e A N nonzero live outputs off p v size D C ⟨j,cD⟩
      large top (lowR offR) transverse).2 ordinary
  · intro large C top
    exact (freeCentre_topDirections E ind e A sym rank N d ker outputs off live size p v D C ⟨j,cD⟩
      large top capR).2

end DimensionGrowth.PlaneConicFour
