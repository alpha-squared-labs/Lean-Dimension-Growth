/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarDilationGraphCut
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierSelectedGraphParameterLabels

/-! The original signed graph gives one relative canonical tree on the
entire punctured scalar parameter line. -/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry MvPolynomial
namespace DimensionGrowth.ScalarDilation
open Deligne Fourier.FiniteParameterChart BettiPhaseGraph
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] {n : ℕ} (A : Phase k 0 n)
local notation "Ω" => Alg k
local notation "orig" => graph (A.domain 0) (A.value 0) (A.unit 0)
local notation "sp" t:arg => Spec.map (CommRingCat.ofHom t)

/-- The phase coordinate in the relative chart is divided by the invertible
parameter, so pullback of the original tree selects the scaled graph. -/
def relativeGraphCut {R : Type} [CommRing R] (φ : (Ω) →+* R) (t : Rˣ) (d : ℕ) :
    OpenClosedCut (Spec (.of (Poly R (n+2)))) :=
  (canonicalSupportCut (Ω) (orig) d).pull (sp (graphScaleMap n φ (↑t⁻¹ : R)))

theorem relativeGraphCut_fibre {b : ℕ} (size : A.bounded b) {R : Type} [CommRing R]
    (φ : (Ω) →+* R) (t : Rˣ) (e : R →+* (Ω)) (ground : ∀ x, e (φ x) = x) (d : ℕ) :
    (relativeGraphCut A φ t d).pull (sp (MvPolynomial.map (σ:=Fin (n+2)) e)) =
      canonicalSupportCut (Ω) (graph (A.domain 0) (fun x ↦ e (t:R) * A.value 0 x) (A.unit 0)) d := by
  let s := Units.map e.toMonoidHom t
  have eq : (MvPolynomial.map e).comp (graphScaleMap n φ (↑t⁻¹ : R)) =
      graphScaleMap n (RingHom.id (Ω)) (↑s⁻¹ : Ω) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [graphScaleMap,ground]
    · intro i
      by_cases h : i = (0:Fin 2).natAdd n <;> simp [graphScaleMap,h,s]
  rw [relativeGraphCut,OpenClosedCut.pull_comp,← Spec.map_comp]
  have square : (CommRingCat.ofHom (graphScaleMap n φ (↑t⁻¹ : R))) ≫
      CommRingCat.ofHom (MvPolynomial.map e) = CommRingCat.ofHom (graphScaleMap n (RingHom.id (Ω)) (↑s⁻¹ : Ω)) :=
    CommRingCat.hom_ext eq
  rw [square]
  exact canonicalCut_scaleGraph s _ _ _ (complexity_nullary A size) d

variable (I : Ideal (Poly (Alg k) 1))
local notation "D" => (X (0 : Fin 1) : Poly (Alg k) 1)
local notation "Q" => Poly (Alg k) 1 ⧸ I
local notation "Loc" => Localization.Away (Ideal.Quotient.mk I (D))
local notation "incl" => (algebraMap (Q) (Loc)).comp ((Ideal.Quotient.mk I).comp C)
local notation "t" => (IsLocalization.Away.algebraMap_isUnit (S:=(Loc)) (Ideal.Quotient.mk I (D))).unit

/-- Exactly the fibrewise tree equality requested by
`constructibleSignedCompactLissity_of_selectedGraph`, for every point in
the principal open where the scalar coordinate is nonzero. -/
theorem puncturedGraphCut_fibre {b : ℕ} (size : A.bounded b) (z : points I (D)) (d : ℕ) :
    (relativeGraphCut A (incl) (t) d).pull (sp (MvPolynomial.map (σ:=Fin (n+2)) (evaluation I (D) z))) =
      canonicalSupportCut (Ω) (graph ((dilation A).domain z.val) ((dilation A).value z.val) ((dilation A).unit z.val)) d := by
  have ev (P : Poly (Ω) 1) : evaluation I (D) z (algebraMap (Q) (Loc) (Ideal.Quotient.mk I P)) = eval z.val P := by
    rw [Fourier.FiniteParameterChart.evaluation,IsLocalization.Away.lift_eq]
    rfl
  have val : evaluation I (D) z ((t) : Loc) = z.val 0 := (ev (D)).trans (eval_X _)
  simpa only [val,dilation] using relativeGraphCut_fibre A size (incl) (t) (evaluation I (D) z)
    (fun c ↦ (ev (C c)).trans (eval_C _)) d

end DimensionGrowth.ScalarDilation
