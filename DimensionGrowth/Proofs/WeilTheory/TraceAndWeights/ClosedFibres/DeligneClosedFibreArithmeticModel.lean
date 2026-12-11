/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ClosedFibres.DeligneClosedRegularFunctions
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.PhaseFamilies.DelignePolynomialGaloisDescent
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ClosedFibres.DeligneClosedFibreDeckOperators
import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.FibreBounds.BettiGeometricFibres
import DimensionGrowth.Proofs.EtaleCohomology.BettiBounds.PolynomialPhases.BettiPhaseGraph

/-! On a closed geometric fibre both the equations and the two regular
functions descend to the specified finite extension. This supplies the
arithmetic model for every translated trace. -/
public noncomputable section
open MvPolynomial
namespace DimensionGrowth.Deligne
set_option quotPrecheck false
variable {k E : Type} [Field k] [Fintype k] [Field E] [Fintype E] [Algebra k E]
    {m n : ℕ} (j : E →ₐ[k] Alg k) (A : Phase k m n) (desc : A.definedOver) (z : Vec E m)
local notation "Ω" => Alg k
local notation "t" => extendVec j.toRingHom z
local notation "S" => A.domain (t)
local notation "ev" y:arg => eval₂Hom j.toRingHom y

omit [Fintype k] [Fintype E] in
private theorem fibre_regular_functions {b : ℕ} (size : A.bounded b) :
    regOn (S) (A.value (t)) ∧ regOn (S) (A.unit (t)) := by
  let phase := A.geometricFibre (t)
  have bound := A.geometricFibre_bounded size (t)
  have h (i : Fin 2) := BettiPhaseGraph.section_regular_of_bounded phase bound (Fin.natAdd n i)
  have eq (i : Fin 2) (x : Vec Ω n) :
      BettiPhaseGraph.sectionPoint (phase.value 0) (phase.unit 0) x (Fin.natAdd n i) =
        ![A.value (t) x,A.unit (t) x] i := Fin.append_right ..
  have hv := h 0
  have hu := h 1
  simp only [eq] at hv hu
  exact ⟨by simpa [phase,Phase.geometricFibre] using hv,by simpa [phase,Phase.geometricFibre] using hu⟩

omit [Fintype k] in
include desc in
theorem closedFibre_arithmeticPolynomials {b : ℕ} (size : A.bounded b)
    (closed : zeroLocus Ω (vanishingIdeal Ω (S)) = (S)) :
    ∃ (I : Ideal (Poly E n)) (P Q : Poly E n),
      (∀ y, y ∈ (S) ↔ ∀ f ∈ I, (ev y) f = 0) ∧
      ∀ y ∈ (S), (ev y) P = A.value (t) y ∧ (ev y) Q = A.unit (t) y := by
  let := j.toRingHom.toAlgebra
  have : IsScalarTower k E Ω := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun a ↦ (j.commutes a).symm)
  have : IsAlgClosure E Ω := ⟨inferInstance,Algebra.IsAlgebraic.tower_top (K := k) (A := Ω) E⟩
  have act (σ : Ω ≃ₐ[E] Ω) : extendVec (σ.restrictScalars k).toRingHom (t) = (t) :=
    funext fun i ↦ σ.commutes (z i)
  have eq (σ : Ω ≃ₐ[E] Ω) (y : Vec Ω n) := desc (σ.restrictScalars k) (t) y
  simp only [act] at eq
  have stable (σ : Ω ≃ₐ[E] Ω) (y : Vec Ω n) (hy : y ∈ S) : extendVec σ.toRingHom y ∈ S :=
    (eq σ y).1.mpr hy
  obtain ⟨I,hI⟩ := stable_closed_equations (E := E) (S) stable closed
  have r := fibre_regular_functions j A z size
  obtain ⟨P,hP⟩ := equivariant_polynomial_descends (E := E) (S) (A.value (t)) stable
    (fun σ y hy ↦ ((eq σ y).2 hy).1) (closed_regular_polynomial _ _ closed r.1)
  obtain ⟨Q,hQ⟩ := equivariant_polynomial_descends (E := E) (S) (A.unit (t)) stable
    (fun σ y hy ↦ ((eq σ y).2 hy).2) (closed_regular_polynomial _ _ closed r.2)
  exact ⟨I,P,Q,hI,fun y hy ↦ ⟨hP y hy,hQ y hy⟩⟩

include desc in
/-- All finite extensions, arbitrary bounded regular phase and arbitrary
nonempty closed fibre, with the original ambient cohomological cutoff. -/
theorem closedFibre_deckModel {b : ℕ} (size : A.bounded b) (pt : (S).Nonempty)
    (closed : zeroLocus Ω (vanishingIdeal Ω (S)) = (S))
    (p e : ℕ) [Fact p.Prime] [CharP E p] (card : Fintype.card E = p^e)
    (hp : 2 ≠ p) (ι : ℚ_[2] →+* ℂ) :
    ∃ D : PhaseDeckOperators k,
      (∀ i α, (D.frobenius i).charpoly.IsRoot α → CompactWeightSource E ι i α) ∧
      (∀ g : PhaseDeck k, (Nat.card (phaseTranslatedLifts j A desc z (phaseDeckCoordinates k g)) : ℂ) =
        ∑ i ∈ Finset.range (2*n+1), (-1 : ℂ)^i * LinearMap.trace ℂ _ (D.action i g ∘ₗ D.frobenius i)) ∧
      ∀ ψ : AddChar k ℂ,
        (extensionSum A j ψ z = ∑ i ∈ Finset.range (2*n+1), (-1 : ℂ)^i * (D.signedSpectrum ψ i).sum) ∧
        ∀ i α, α ∈ D.signedSpectrum ψ i → ∃ w : ℤ, w ≤ i ∧ IsAlgebraic ℚ α ∧
          ‖α‖ = (Fintype.card E : ℝ)^((w : ℝ)/2) := by
  obtain ⟨I,P,Q,cut,values⟩ := closedFibre_arithmeticPolynomials j A desc z size closed
  obtain ⟨D,source,weight,count⟩ := closedFibre_allTracesAndWeights j A desc z I P Q size pt cut values p e card hp ι
  have : CharP k p := (algebraMap k E).charP (algebraMap k E).injective p
  have odd : ringChar k ≠ 2 := (ringChar.eq k p) ▸ hp.symm
  exact ⟨D,source,count,fun ψ ↦ ⟨D.signedSpectrum_trace j A desc z ψ odd size count,weight ψ⟩⟩

end DimensionGrowth.Deligne
