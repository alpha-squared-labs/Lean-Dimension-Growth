/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Boundary.WeilUniversalPhaseParameters
public import DimensionGrowth.Proofs.Fourier.CubicRatio.Descent.RatioSpatialTorusCoordinates

/-! Smooth-leading-form parameter maps for a polynomial family over an
arbitrary affine base, including the binary scalar family. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.WeilDeformation
attribute [local instance] MvPolynomial.gradedAlgebra
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000
variable (k : Type) [Field k] {A : Type} [CommRing A] [Algebra k A]

/-- Coefficient map into the universal degree-bounded phase family. -/
@[expose] def familyCoefficients {m : ℕ} (d : ℕ) (F : Poly A m) : CoeffRing k m d →ₐ[k] A :=
  aeval (fun a : AffineTerms m d ↦ F.coeff a.val)

theorem familyCoefficients_phase {m d : ℕ} (F : Poly A m) (deg : F.totalDegree ≤ d) :
    map (familyCoefficients k d F).toRingHom (universalPhase k m d) = F := by
  rw [universalPhase,map_affineFromCoefficients]
  simpa [familyCoefficients,Function.comp_def] using affineFromCoefficients_recover F deg

/-- Scaling a projective leading form by a unit does not change the
discriminant open over any coefficient ring. -/
theorem smoothFormOpen_mulUnit {m : ℕ} (F : Poly A (m+1)) (v : Aˣ) :
    smoothFormOpen (C (v:A) * F) = smoothFormOpen F := by
  have same : projectiveSingularSet (C (v:A) * F) = projectiveSingularSet F := by
    ext x
    rw [mem_projectiveSingularSet,mem_projectiveSingularSet]
    have unit := v.isUnit.map (C : A →+* Poly A (m+1))
    change (_ ∈ x.asHomogeneousIdeal.toIdeal ∧ ∀ i, _ ∈ x.asHomogeneousIdeal.toIdeal) ↔
      (_ ∈ x.asHomogeneousIdeal.toIdeal ∧ ∀ i, _ ∈ x.asHomogeneousIdeal.toIdeal)
    simp only [pderiv_C_mul,Ideal.unit_mul_mem_iff_mem _ unit]
  simp only [smoothFormOpen,same]

variable {K : Type} [Field K] [IsAlgClosed K] [Algebra K A]
/-- A unit times the base change of a fixed geometrically smooth leading
form gives a morphism from the whole affine base into Deligne's smooth open. -/
theorem familyCoefficients_mapsTo_smooth {m d : ℕ} (F : Poly A (m+1)) (degree : F.totalDegree ≤ d+1)
    (G : Poly K (m+1)) (hom : G.IsHomogeneous (d+1)) (smooth : singularCone G ⊆ {0})
    (v : Aˣ) (lead : homogeneousComponent (d+1) F = C (v:A) * map (algebraMap K A) G) :
    Set.range (Spec.map (CommRingCat.ofHom (familyCoefficients k (d+1) F).toRingHom)).base ⊆
      (parameterOpen k m d).carrier := by
  let a := familyCoefficients k (d+1) F
  have full : smoothFormOpen G = ⊤ := by
    have good := (smoothFormOpen_geometric G d hom).mpr smooth
    exact top_unique fun z _ ↦ Subsingleton.elim z (IsLocalRing.closedPoint K) ▸ good
  have h : (Spec.map (CommRingCat.ofHom a.toRingHom)) ⁻¹ᵁ parameterOpen k m d = ⊤ := by
    rw [parameterOpen,smoothFormOpen_baseChange,boundary_map_homogeneousComponent,
      familyCoefficients_phase k F degree,lead,smoothFormOpen_mulUnit,←smoothFormOpen_baseChange,full]
    rfl
  rintro _ ⟨x,rfl⟩
  exact (show x ∈ (Spec.map (CommRingCat.ofHom a.toRingHom)) ⁻¹ᵁ parameterOpen k m d from h ▸ trivial)

end DimensionGrowth.WeilDeformation
