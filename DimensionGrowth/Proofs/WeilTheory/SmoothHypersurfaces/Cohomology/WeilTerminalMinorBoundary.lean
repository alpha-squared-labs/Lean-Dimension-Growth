/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Cohomology.WeilTerminalBoundaryTests
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Cohomology.WeilTerminalJacobianFaces
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.FiniteCoefficients.WeilFiniteRootSmoothLocus

/-! The terminal Jacobian tests give smoothness of the canonical boundary
on neighbourhoods inside the actual affine hypersurface. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace MvPolynomial
namespace DimensionGrowth.WeilDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {R : Type} [CommRing R] {n : ℕ} (G : Poly R n)
local notation "I₀" => (Ideal.span {G} : Ideal (Poly R n))
local notation "q₀" => Ideal.Quotient.mk (I₀)
local notation "h₀" => Spec.algebraMap R (Poly R n ⧸ (I₀))

private theorem terminalFaceSmooth_of_patchCover (J : Ideal (Poly R n)) (V : (Spec (.of (Poly R n ⧸ (I₀)))).Opens)
    (patch : ∀ (p : PrimeSpectrum (Poly R n ⧸ (I₀) ⊔ J)), terminalFaceImmersion (I₀) J p ∈ V →
      ∃ j : Fin n, Ideal.Quotient.mk ((I₀) ⊔ J) (pderiv j G) ∉ p.asIdeal ∧
        Algebra.Smooth R (Localization.Away (Ideal.Quotient.mk ((I₀) ⊔ J) (pderiv j G)))):
    Smooth ((terminalFaceImmersion (I₀) J ∣_ V) ≫ V.ι ≫ (h₀)) := by
  let i := terminalFaceImmersion (I₀) J
  change Smooth ((i ∣_ V) ≫ V.ι ≫ _)
  rw [morphismRestrict_ι_assoc,show i ≫ (h₀) = Spec.algebraMap R (Poly R n ⧸ (I₀) ⊔ J) by
    rw [← Spec.map_comp]; rfl]
  apply finiteRootSmoothOpenOfPatches
  intro p hp
  obtain ⟨j,hj,sm⟩ := patch p hp
  exact ⟨_,hj,sm⟩

private theorem terminalFace_value (J : Ideal (Poly R n)) (p : PrimeSpectrum (Poly R n ⧸ (I₀) ⊔ J))
    (x : Poly R n) (mem : x ∈ J) : (q₀) x ∈ (terminalFaceImmersion (I₀) J p).asIdeal := by
  change Ideal.Quotient.mk ((I₀) ⊔ J) x ∈ p.asIdeal
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (show x ∈ (I₀) ⊔ J from (show J ≤ (I₀) ⊔ J from le_sup_right) mem)]
  exact p.asIdeal.zero_mem

/-- On an arbitrary open of the hypersurface, a Jacobian direction at
every prime which avoids each vanishing marked coordinate certifies the
ambient and all scheme-theoretic coordinate-face intersections. -/
theorem terminalBoundarySums_of_minorCover {k : Type} [Field k] [Algebra k R]
    [Smooth (Spec.algebraMap k R)] (s t : Fin n) (st : s ≠ t) (a b : ℕ)
    (V : (Spec (.of (Poly R n ⧸ (I₀)))).Opens)
    (minor : ∀ p ∈ V, ∃ j : Fin n, (q₀) (pderiv j G) ∉ p.asIdeal ∧
      ((q₀) (X s) ∈ p.asIdeal → j ≠ s) ∧ ((q₀) (X t) ∈ p.asIdeal → j ≠ t)) :
    smoothBoundarySums (terminalSpatialOpen (I₀) V (X s) (X t) a b) (V.ι ≫ (h₀)) := by
  have : Smooth (V.ι ≫ (h₀)) := by
    apply finiteRootSmoothOpenOfPatches
    intro p hp
    obtain ⟨j,hj,-⟩ := minor p hp
    exact ⟨_,hj,terminalHypersurfacePatch G j⟩
  apply terminalSpatialBoundarySums _ _ _ (Spec.algebraMap k R)
  · intro _
    apply terminalFaceSmooth_of_patchCover
    intro p hp
    obtain ⟨j,hj,hs,-⟩ := minor _ hp
    exact ⟨j,hj,terminalOneFacePatch G j s (hs (terminalFace_value G _ p _ (Ideal.subset_span (Set.mem_singleton _))))⟩
  · intro _
    apply terminalFaceSmooth_of_patchCover
    intro p hp
    obtain ⟨j,hj,-,ht⟩ := minor _ hp
    exact ⟨j,hj,terminalOneFacePatch G j t (ht (terminalFace_value G _ p _ (Ideal.subset_span (Set.mem_singleton _))))⟩
  · intro _ _
    apply terminalFaceSmooth_of_patchCover
    intro p hp
    obtain ⟨j,hj,hs,ht⟩ := minor _ hp
    exact ⟨j,hj,terminalTwoFacePatch G j s t
      (hs (terminalFace_value G _ p _ (Ideal.subset_span (Set.mem_insert ..))))
      (ht (terminalFace_value G _ p _ (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))) st⟩

/-- A minor at a single prime suffices locally, including when its
direction is a marked coordinate invertible at that prime. -/
theorem terminalBoundaryNeighborhood_of_minor {k : Type} [Field k] [Algebra k R]
    [Smooth (Spec.algebraMap k R)] (s t : Fin n) (st : s ≠ t) (a b : ℕ)
    (V : (Spec (.of (Poly R n ⧸ (I₀)))).Opens) (p : PrimeSpectrum (Poly R n ⧸ (I₀))) (hp : p ∈ V)
    (j : Fin n) (der : (q₀) (pderiv j G) ∉ p.asIdeal)
    (allow : (q₀) (X j) ∉ p.asIdeal ∨ (j ≠ s ∧ j ≠ t)) :
    ∃ W : (Spec (.of (Poly R n ⧸ (I₀)))).Opens, p ∈ W ∧ W ≤ V ∧
      smoothBoundarySums (terminalSpatialOpen (I₀) W (X s) (X t) a b) (W.ι ≫ (h₀)) := by
  let D : (Spec (.of (Poly R n ⧸ (I₀)))).Opens := V ⊓ PrimeSpectrum.basicOpen ((q₀) (pderiv j G))
  rcases allow with unit | ⟨js,jt⟩
  · let W : (Spec (.of (Poly R n ⧸ (I₀)))).Opens := D ⊓ PrimeSpectrum.basicOpen ((q₀) (X j))
    refine ⟨W,⟨⟨hp,der⟩,unit⟩,inf_le_left.trans inf_le_left,
      terminalBoundarySums_of_minorCover G (k:=k) s t st a b W ?_⟩
    intro x hx
    refine ⟨j,hx.1.2,?_,?_⟩
    · rintro hs rfl
      exact hx.2 hs
    · rintro ht rfl
      exact hx.2 ht
  · refine ⟨D,⟨hp,der⟩,inf_le_left,terminalBoundarySums_of_minorCover G (k:=k) s t st a b D ?_⟩
    exact fun x hx ↦ ⟨j,hx.2,fun _ ↦ js,fun _ ↦ jt⟩

end DimensionGrowth.WeilDeformation
