/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Cohomology.WeilReciprocalPhaseOverlap
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.FiniteCoefficients.WeilFiniteRootImagePullback

/-! The true scheme-theoretic image of the affine phase cover, on every
toric chart over a reciprocal spatial and root pivot. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
namespace DimensionGrowth.WeilDeformation
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

private theorem liftFinitePhaseTransition (R : Type) [CommRing R] (n d q : ℕ) {V : Scheme}
    (t : V ⟶ (phaseModifiedAmbient R n d q).left) (b : V ⟶ Spec (.of (Poly (Poly R n) 1)))
    (eq : b ≫ biprojectiveChart R n 0 0 = t ≫ (phaseModifiedAmbient R n d q).hom) :
    b ≫ modifiedFinitePhaseChart R n d q = t := by
  let o := modifiedFinitePhaseChart R n d q
  let c := biprojectiveChart R n 0 0
  let p := (phaseModifiedAmbient R n d q).hom
  have mem : Set.range t ⊆ Set.range o := by
    rintro _ ⟨x,rfl⟩
    change t x ∈ (modifiedFinitePhaseChart R n d q).opensRange
    rw [modifiedFinitePhaseChart_range]
    exact ⟨b x,congrArg (fun f : V ⟶ _ ↦ f x) eq⟩
  let l := IsOpenImmersion.lift o t mem
  have lfac : l ≫ o = t := IsOpenImmersion.lift_fac ..
  have bc : l = b := by
    apply (cancel_mono c).mp
    rw [show c = o ≫ p from (modifiedFinitePhaseChart_over R n d q).symm,←Category.assoc,lfac]
    rw [show o ≫ p = c from modifiedFinitePhaseChart_over R n d q]
    exact eq.symm
  exact bc ▸ lfac

variable {R : Type} [CommRing R] {m : ℕ}
local notation "B₀" => Poly R m
local notation "A₂" => Poly (B₀) 2
local notation "T₀" => Poly R (m+1)
local notation "a₀" => ((X 0 : A₂)*X 1)
local notation "L₀" => Localization.Away (a₀)
local notation "π₀" => algebraMap (A₂) (L₀)

private theorem reciprocalPathUnits {A B : Type} [CommRing A] [CommRing B]
    (π : Poly A 2 →+* B) (units : IsUnit (π (X 0)) ∧ IsUnit (π (X 1)))
    {d q : ℕ} {v : Poly A 2 →ₐ[A] Poly A 2} (path : EuclideanPath A d q v) :
    IsUnit (π (v (X 0))) ∧ IsUnit (π (v (X 1))) := by
  induction path with
  | terminal => exact units
  | leftLeaf => simpa [boundaryBlowupFirst] using And.intro units.1 (units.1.mul units.2)
  | rightLeaf => simpa [boundaryBlowupSecond] using And.intro (units.1.mul units.2) units.2
  | leftChild _ _ _ _ ih => simpa [boundaryBlowupFirst] using And.intro ih.1 (ih.1.mul ih.2)
  | rightChild _ _ _ _ ih => simpa [boundaryBlowupSecond] using And.intro (ih.1.mul ih.2) ih.2

private theorem affinePhaseKernel (F : T₀) (q : ℕ) : (phaseClosedEmbedding (finiteRootUnivariate F q)).ker =
    affineBoundaryIdeal (Ideal.span {finiteRootAffinePolynomial F q}) := by
  rw [phaseClosedEquation]
  have eq : uniqueAlgEquiv (T₀) (Fin 1) (finiteRootAffinePolynomial F q) = finiteRootUnivariate F q := by
    simp [finiteRootUnivariate,finiteRootAffinePolynomial,uniqueAlgEquiv]
  rw [←eq,AlgEquiv.symm_apply_apply]

/-- The pullback of the kernel defining the modified compactification is
the saturation of the explicit reciprocal equation by the coordinate torus. -/
theorem reciprocalPhaseImage [IsDomain R] [IsNoetherianRing R]
    (a : Fin (m+1)) (F : T₀) (d q : ℕ) (deg : F.totalDegree ≤ d)
    {v : A₂ →ₐ[B₀] A₂} (path : EuclideanPath (B₀) d (q+1) v)
    (u : Spec (.of (A₂)) ⟶ (phaseModifiedAmbient R (m+1) d (q+1)).left) [IsOpenImmersion u]
    (chart : u ≫ (phaseModifiedAmbient R (m+1) d (q+1)).hom = planeMap (B₀) v ≫ phasePlaneChart R m 0 a.succ 1) :
    (modifiedCoverImmersion R (m+1) d (q+1) (finiteRootUnivariate F q)).ker.comap u =
      affineBoundaryIdeal (torusClosureIdeal (v (reciprocalPhaseEquation a F d q))) := by
  let π := π₀
  let ρ := π.comp v.toRingHom
  have h := IsLocalization.Away.algebraMap_isUnit (S:=L₀) (a₀)
  rw [map_mul,(Commute.all _ _).isUnit_mul_iff] at h
  obtain ⟨zu,wu⟩ := reciprocalPathUnits π h path
  let z := zu.unit
  let w := wu.unit
  let b := Spec.map (CommRingCat.ofHom (reciprocalAffineMap ρ a z w))
  let l := Spec.map (CommRingCat.ofHom π)
  let f := v (reciprocalPhaseEquation a F d q)
  let c := biprojectiveChart R (m+1) 0 0
  let o := modifiedFinitePhaseChart R (m+1) d (q+1)
  let p := (phaseModifiedAmbient R (m+1) d (q+1)).hom
  have eq : b ≫ c = (l ≫ u) ≫ p := by
    rw [Category.assoc,chart,←Category.assoc l,←Spec.map_comp]
    exact reciprocalAffineMap_commutes ρ a z w zu.unit_spec.symm wu.unit_spec.symm
  have range := phaseResolvedTorusOverlap R m 0 a.succ 1 d (q+1) (Fin.succ_succAbove_zero a) rfl path u chart
  have eqn : (phaseClosedEmbedding (finiteRootUnivariate F q)).ker.comap b =
      affineBoundaryIdeal ((Ideal.span {f}).map π) := by
    rw [affinePhaseKernel,affineBoundaryIdeal_pull,Ideal.map_span,Ideal.map_span,Set.image_singleton,Set.image_singleton]
    apply congrArg affineBoundaryIdeal
    have h := reciprocalPhaseEquation_overlap ρ a z w zu.unit_spec.symm wu.unit_spec.symm F d q deg
    exact (Ideal.span_singleton_mul_left_unit ((z.isUnit.pow d).mul (w.isUnit.pow (q+1))) _).symm.trans
      (congrArg (fun r : L₀ ↦ Ideal.span {r}) h.symm)
  have : QuasiCompact (phaseClosedEmbedding (finiteRootUnivariate F q) ≫ o) := quasiCompact_of_noetherianSpace_source _
  rw [modifiedCoverImmersion_factor]
  exact phaseChartImageIdeal o _ u (a₀) b range (liftFinitePhaseTransition R (m+1) d (q+1) _ b eq) (Ideal.span {f}) eqn

end DimensionGrowth.WeilDeformation
