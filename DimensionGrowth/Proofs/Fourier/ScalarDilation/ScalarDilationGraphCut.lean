/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ParameterSpaces.EndpointOrthogonalityOpenMapCanonicalCut
public import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiPhaseGraph
public import DimensionGrowth.Statements.Local

/-! Dilating the additive coordinate fixes the original domain and the
Kummer coordinate of a signed graph and transports its entire canonical cut. -/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry MvPolynomial
namespace DimensionGrowth.ScalarDilation
open EndpointOrthogonality BettiPhaseGraph Deligne CurveMarkedIdeal FourierConstructibleCurve
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

/-- Pullback on polynomial functions when the additive coordinate is
multiplied by `s`; the Kummer coordinate is unchanged. -/
def graphScaleMap {K R : Type} [CommRing K] [CommRing R] (n : ℕ) (φ : K →+* R) (s : R) :
    Poly K (n+2) →+* Poly R (n+2) :=
  eval₂Hom (C.comp φ) (fun i ↦ if i = (0:Fin 2).natAdd n then C s * X i else X i)

theorem graphScaleMap_comp_inverse {R : Type} [CommRing R] (n : ℕ) (s t : R) (h : t*s=1) :
    (graphScaleMap n (RingHom.id R) s).comp (graphScaleMap n (RingHom.id R) t) = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [graphScaleMap]
  · intro i
    by_cases eq : i = (0:Fin 2).natAdd n
    · simp [graphScaleMap,eq,← mul_assoc,← map_mul,h]
    · simp [graphScaleMap,eq]

def graphScaleEquiv {R : Type} [CommRing R] (n : ℕ) (u : Rˣ) : Poly R (n+2) ≃+* Poly R (n+2) :=
  RingEquiv.ofRingHom (graphScaleMap n (RingHom.id R) u) (graphScaleMap n (RingHom.id R) (↑u⁻¹ : R))
    (graphScaleMap_comp_inverse n _ _ u.inv_val) (graphScaleMap_comp_inverse n _ _ u.val_inv)

private def scaledPoint {K : Type} [Field K] {n : ℕ} (s : K) (x : Vec K (n+2)) : Vec K (n+2) :=
  fun i ↦ if i = (0:Fin 2).natAdd n then s*x i else x i

private theorem scalePoint_prime {K : Type} [Field K] {n : ℕ} (s : K) (x : Vec K (n+2)) :
    (Spec.map (CommRingCat.ofHom (graphScaleMap n (RingHom.id K) s))) (parameterPoint (aeval x)) =
      parameterPoint (aeval (scaledPoint s x)) := by
  have evalEq : (eval x).comp (graphScaleMap n (RingHom.id K) s) = eval (scaledPoint s x) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [graphScaleMap]
    · intro i
      by_cases eq : i = (0:Fin 2).natAdd n <;> simp [graphScaleMap,scaledPoint,eq]
  apply PrimeSpectrum.ext
  ext P
  change eval x (graphScaleMap n (RingHom.id K) s P) = 0 ↔ eval (scaledPoint s x) P = 0
  change ((eval x).comp _) P = 0 ↔ _
  rw [evalEq]

private theorem graph_fields {K : Type} [Field K] {n : ℕ} (S : Set (Vec K n)) (v u : Vec K n → K)
    (x : Vec K (n+2)) : x ∈ graph S v u ↔
    front x ∈ S ∧ back (m:=n) x 0 = v (front x) ∧ back (m:=n) x 1 = u (front x) := by
  constructor
  · intro h
    exact ⟨h.1,congrFun h.2 0,congrFun h.2 1⟩
  · rintro ⟨hm,hv,hu⟩
    exact ⟨hm,by funext j; fin_cases j <;> assumption⟩

/-- The equality holds at every recursive depth, including all successive
closed boundary branches. -/
theorem canonicalCut_scaleGraph {K : Type} [Field K] [IsAlgClosed K] {n : ℕ} (s : Kˣ)
    (S : Set (Vec K n)) (v u : Vec K n → K) {b : ℕ} (size : complexity (graph S v u) b) (d : ℕ) :
    (canonicalSupportCut K (graph S v u) d).pull (Spec.map (CommRingCat.ofHom
      (graphScaleMap n (RingHom.id K) (↑s⁻¹ : K)))) = canonicalSupportCut K (graph S (fun x ↦ (s:K) * v x) u) d := by
  obtain ⟨w,zs,_,_,sub,_,rule⟩ := boundedZeroPatterns size
  let W := polynomialPatternLocus w zs
  have points (x : Vec K (n+2)) : parameterPoint (aeval x) ∈ W ↔ x ∈ graph S v u := by rw [rule x]; rfl
  apply canonicalSupportCut_pull_of_open _ _ _ (PrimeSpectrum.homeomorphOfRingEquiv (graphScaleEquiv n s)).isOpenMap
    W (polynomialPatternLocus_constructible w zs sub) points _ d
  intro x
  rw [scalePoint_prime,points,graph_fields,graph_fields]
  have left : front (m:=n) (n:=2) (scaledPoint (↑s⁻¹ : K) x) = front x := by
    funext j
    have ne : j.castAdd 2 ≠ (0:Fin 2).natAdd n := fun e ↦ by have := congrArg Fin.val e; simp at this; omega
    simp [front,scaledPoint,ne]
  have right : (1:Fin 2).natAdd n ≠ (0:Fin 2).natAdd n := fun e ↦ by have := congrArg Fin.val e; simp at this
  rw [left]
  simp only [back,scaledPoint,ite_true,ite_eq_right right]
  exact and_congr_right fun _ ↦ and_congr_left fun _ ↦ by
    constructor
    · intro h
      simp [← h]
    · intro h
      simp [h]

end DimensionGrowth.ScalarDilation
