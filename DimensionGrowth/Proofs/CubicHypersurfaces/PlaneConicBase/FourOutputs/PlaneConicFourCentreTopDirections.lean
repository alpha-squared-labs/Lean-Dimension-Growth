/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PlaneConicBase.FourOutputs.PlaneConicFourFreeCentreSpan
import DimensionGrowth.Proofs.ExponentialSums.PolynomialPhases.TopPhaseLevelComponents
import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.ProjectedSpecialBoundary
import all DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Displacement.MidpointComponentGauss

/-! The top components of the actual two-endpoint incidence may meet
the deleted hyperplanes in their closure. Their Fourier directions are
read from the dense constructible part on the same endpoint mask. -/
public noncomputable section
open Module Matrix MvPolynomial
namespace DimensionGrowth.PlaneConicFour
variable {k : Type} [Field k] {n : ℕ}
local notation "Ω" => Alg k

private theorem onPlaneTopSlice (E : Endpoint k n 4 4) (ind : LinearIndependent Ω E.H)
    (e : Vec Ω 4 ≃ₗ[Ω] Vec Ω 4) (p v : Vec Ω 4) {b d : ℕ}
    (size : complexity E.openSet b) (S C : Set (Vec Ω (4+2))) (cx : ∃ a,complexity S a)
    (dim : affineDim S=(d+1:ℕ)) (top : topComponent S C (d+1))
    (small : dimAtMost (S \ onPlaneCentre E ind e p v) d) :
    let T := (S∩C)∩onPlaneCentre E ind e p v
    (∃ a,complexity T a) ∧ ((d+1:ℕ):WithBot ℕ∞)≤affineDim T := by
  intro T
  have closed : zeroLocus Ω (vanishingIdeal Ω C)=C := top.1
  have ideal := minimalComponent_intersection_ideal S (vanishingIdeal Ω C) (topComponent_minimalPrime dim top)
  rw [closed] at ideal
  have dense : affineDim (S∩C)=(d+1:ℕ) := by
    rw [affineDim,ideal]
    exact top.2.2.1
  obtain ⟨a,cS⟩ := cx
  obtain ⟨f,cC⟩ := zeroLocus_complexity (vanishingIdeal Ω C)
  obtain ⟨_,cPlane⟩ := onPlaneCentre_complexity n b
  refine ⟨⟨_,(cS.inter (closed ▸ cC)).inter (cPlane k E ind e size p v)⟩,?_⟩
  apply affineDim_ge_succ_of_not_dimAtMost T
  intro cap
  have covers : S∩C⊆T ∪ (S \ onPlaneCentre E ind e p v) := by
    rintro z hz
    by_cases on : z∈onPlaneCentre E ind e p v
    · exact Or.inl ⟨hz,on⟩
    · exact Or.inr ⟨hz.1,on⟩
  have h : affineDim (S∩C)≤d := affineDim_le_of_dimAtMost (dimAtMost_subset covers (dimAtMost_union cap small))
  rw [dense] at h
  exact (by omega : ¬ d+1≤d) (by exact_mod_cast h)

private theorem coefficientDirections_le (D : Vec Ω (4+2) → Vec Ω (4+4))
    {S C : Set (Vec Ω (4+2))} (inside : S⊆C) :
    outputDirections D S≤outputDirections D C := by
  apply Submodule.span_mono
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact ⟨x,inside hx,y,inside hy,rfl⟩

/-- If the part off the marked plane has dimension at most two, each
three-dimensional top component at fixed scale has three directions.
A nonzero conic level gives a fourth direction in that component. -/
theorem fixedCentre_topDirections [NeZero (2:Ω)] (E : Endpoint k n 4 4) (ind : LinearIndependent Ω E.H)
    (e : Vec Ω 4 ≃ₗ[Ω] Vec Ω 4) (A : Mat Ω 3) (N : Matrix (Fin 4) (Fin 5) Ω)
    (nonzero : ∃ Z,quad A Z≠0) (live : conicAxis N≠0)
    (outputs : ∀ x,endpointOutputValue E (e x)=N.mulVecLin (planeConicFiveValues A x))
    (off : ∀ x∈E.normalOpen,(e.symm x) 0≠0) (p v : Vec Ω 4) {b : ℕ}
    (size : complexity E.openSet b) (S C : Set (Vec Ω (4+2))) (cx : ∃ a,complexity S a)
    (dim : affineDim S=3) (top : topComponent S C 3)
    (small : dimAtMost (S \ onPlaneCentre E ind e p v) 2) :
    endpointOutputValue E p∉Ω ∙ conicAxis N →
      3≤finrank Ω (outputDirections (endpointCoefficients E p) C) ∧
      ((∀ U : Ω,v+U • endpointOutputValue E p≠0) →
        4≤finrank Ω (outputDirections (endpointCoefficients E p) C)) := by
  intro transverse
  let T := (S∩C)∩onPlaneCentre E ind e p v
  obtain ⟨constructible,large⟩ := onPlaneTopSlice E ind e p v size S C cx (d:=2) dim top small
  have inside : T⊆onPlaneCentre E ind e p v := fun _ h ↦ h.2
  have point : T.Nonempty := by
    by_contra! empty
    change (3:WithBot ℕ∞)≤affineDim T at large
    rw [empty,affineDim,vanishingIdeal_empty,ringKrullDim_eq_bot_of_subsingleton] at large
    exact (by decide : ¬(3:WithBot ℕ∞)≤⊥) large
  obtain ⟨U,α,nu,px,special,read⟩ := onPlaneCentre_fixed E ind e A N outputs off live p v (point.mono inside) transverse
  have mono := Submodule.finrank_mono
    (coefficientDirections_le (endpointCoefficients E p) (show T⊆C from fun _ h ↦ h.1.2))
  have scale : T⊆{z∈onPlaneCentre E ind e p v | back (m:=4) z∈zeroCentreScalarCurve U} :=
    fun _ h ↦ ⟨h.2,(read _ h.2).1⟩
  refine ⟨(fixedCentre_threeDirections E ind e A N outputs off p v U T constructible large scale).trans mono,?_⟩
  intro ordinary
  have na : α≠0 := fun h ↦ ordinary U (special.mp h)
  apply (fixedCentre_fourDirections E e p U α A nonzero px nu na T constructible large ?_).trans mono
  intro z hz
  obtain ⟨ρ,Z,nr,_,eq,rel⟩ := (read z hz.2).2
  exact ⟨ρ,Z,nr,eq,rel⟩

/-- A four-dimensional component lies over the free-scale parameters.
The actual coefficient map gives five independent directions there. -/
theorem freeCentre_topDirections [NeZero (2:Ω)] (E : Endpoint k n 4 4) (ind : LinearIndependent Ω E.H)
    (e : Vec Ω 4 ≃ₗ[Ω] Vec Ω 4) (A : Mat Ω 3) (sym : A.IsSymm) (rank : 1≤A.rank)
    (N : Matrix (Fin 4) (Fin 5) Ω) (d : Vec Ω 5) (ker : N.mulVecLin.ker=Ω ∙ d)
    (outputs : ∀ x,endpointOutputValue E (e x)=N.mulVecLin (planeConicFiveValues A x))
    (off : ∀ x∈E.normalOpen,(e.symm x) 0≠0) (live : conicAxis N≠0) {b : ℕ}
    (size : complexity E.openSet b) (p v : Vec Ω 4)
    (S C : Set (Vec Ω (4+2))) (cx : ∃ a,complexity S a)
    (dim : affineDim S=4) (top : topComponent S C 4)
    (small : dimAtMost (S \ onPlaneCentre E ind e p v) 3) :
    endpointOutputValue E p∈Ω ∙ conicAxis N ∧
      5≤finrank Ω (outputDirections (endpointCoefficients E p) C) := by
  let T := (S∩C)∩onPlaneCentre E ind e p v
  obtain ⟨constructible,large⟩ := onPlaneTopSlice E ind e p v size S C cx (d:=3) dim top small
  have inside : T⊆onPlaneCentre E ind e p v := fun _ h ↦ h.2
  have proportional : endpointOutputValue E p∈Ω ∙ conicAxis N := by
    by_contra transverse
    have cap := (onPlaneCentre_dimensions E ind e A sym rank N outputs off live b size p v).2 transverse
    have le := (affineDim_mono inside).trans (affineDim_le_of_dimAtMost cap)
    exact (by decide : ¬(4:WithBot ℕ∞)≤3) (large.trans le)
  have dirs := freeCentre_fiveDirections E ind e A sym rank N d ker outputs off live size p v T constructible inside large proportional
  exact ⟨proportional,dirs.trans (Submodule.finrank_mono
    (coefficientDirections_le (endpointCoefficients E p) (show T⊆C from fun _ h ↦ h.1.2)))⟩

end DimensionGrowth.PlaneConicFour
