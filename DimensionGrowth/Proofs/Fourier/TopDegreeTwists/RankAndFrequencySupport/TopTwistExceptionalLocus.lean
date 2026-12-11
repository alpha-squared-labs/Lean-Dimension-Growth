/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.PolynomialPhases.TopPhaseLevelComponents
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.FourierTwistPhase
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Characters.PolynomialFamilyTwists
import DimensionGrowth.Proofs.Fourier.ScalarDilation.ScalarProjection
import DimensionGrowth.Proofs.Fourier.EndpointOrthogonality.ScalarEstimates.SingleEndpointDiagonal

/-! The exceptional set and the everywhere bound in `Claim.topDegreeTwists` for the
original frequencies and positive-dimensional constructible fibres. -/

@[expose] public noncomputable section
open scoped Classical
open MvPolynomial Module
namespace DimensionGrowth
namespace Twists

variable {k : Type} [Field k] {p n m b e : ℕ} (T : Twists k p n m)

def levelExceptions (e : ℕ) (z : Vec (Alg k) p) : Set (Vec (Alg k) m) :=
  {w | Fin.append z w∈phaseLevelParameters T.family e}

theorem baseFibre_complexity (size : T.size b) (z : Vec (Alg k) p) : complexity (T.domain z) b := by
  have c := size.2.2.2.1.1.fibre (Fin.append z (0 : Vec (Alg k) m))
  convert c using 1
  ext x
  change x∈T.domain z ↔ (fun i ↦ Fin.append (Fin.append z 0) x (i.natAdd (p+m)))∈
    T.domain (fun i ↦ Fin.append (Fin.append z 0) x ((i.castAdd m).castAdd n))
  simp only [Fin.append_left,Fin.append_right]

theorem levelExceptions_iff (z : Vec (Alg k) p) (w : Vec (Alg k) m)
    (dim : affineDim (T.domain z)=e) (pos : 0<e) :
    w∈T.levelExceptions e z ↔ ∃ C,topComponent (T.domain z) C e ∧ w∈constantPhaseFrequencies
      (fun x ↦ eval (Fin.append z x) (geometric T.phase)) (T.D z) C := by
  have hz : front (Fin.append z w)=z := funext (Fin.append_left z w)
  have hw : back (Fin.append z w)=w := funext (Fin.append_right z w)
  change (∃ c,affineDim {x | x∈T.family.domain (Fin.append z w) ∧ T.family.value (Fin.append z w) x=c}=e) ↔ _
  simp only [Twists.family,hz,hw,←T.phasePolynomial_eval]
  simpa only [Twists.phasePolynomial_eval,constantPhaseFrequencies,Set.mem_ofPred_eq] using
    fullPhaseLevel_iff_component (T.domain z) (T.phasePolynomial z w) dim pos

theorem levelExceptions_codimension (size : T.size b) (finite : T.finiteFibres)
    (z : Vec (Alg k) p) (dim : affineDim (T.domain z)=e) (pos : 0<e) :
    codimAtLeast (T.levelExceptions e z) e := by
  let g := Fin.append (MvPolynomial.C ∘ z) (X : Fin n → Poly (Alg k) n)
  let f := fun i ↦ aeval g (geometric (T.outputs i))
  have formula (x : Vec (Alg k) n) : (fun i ↦ eval x (f i))=T.D z x := by
    funext i
    change aeval (R:=Alg k) x (aeval g (geometric (T.outputs i)))=_
    rw [comp_aeval_apply]
    change aeval (R:=Alg k) _ _=aeval (Fin.append z x) _
    congr 2
    funext j
    cases j using Fin.addCases <;> simp [g]
  apply fourier_topSupport_codim (T.domain z) dim _ (T.D z) _ (fun w hw ↦ (T.levelExceptions_iff z w dim pos).mp hw)
  intro C top
  have bound := finiteOutput_topComponent_span (T.domain z) C f ⟨_,T.baseFibre_complexity size z⟩ dim top (fun y ↦
    (finite z y).subset fun x hx ↦ ⟨hx.1,(formula x).symm.trans hx.2⟩)
  rwa [show (fun x i ↦ eval x (f i))=T.D z from funext formula] at bound

end Twists

theorem topTwist_levelComplexity (b : ℕ) : ∃ d, ∀ (k : Type) [Field k] (p n m : ℕ)
    (T : Twists k p n m), T.size b → ∀ e, complexity (joint (T.levelExceptions e)) d := by
  obtain ⟨d,bound⟩ := phaseLevelParameters_complexity b
  refine ⟨d,?_⟩
  intro k _ p n m T size e
  convert bound k (p+m) n T.family size.2.2.2.1 e using 1
  ext z
  change Fin.append (front z) (back z)∈phaseLevelParameters T.family e ↔ z∈phaseLevelParameters T.family e
  rw [show Fin.append (front z) (back z)=z from Fin.append_castAdd_natAdd]

/-- Uniform everywhere estimate in `Claim.topDegreeTwists`, with no cohomological input. -/
theorem topTwist_trivialBound (b : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ (k : Type) [Field k] [Fintype k] (p n m : ℕ) (T : Twists k p n m)
      (ψ : AddChar k ℂ), T.size b → T.unit=1 → ∀ (z : Vec k p) (w : Vec k m) (e : ℕ),
      affineDim (T.domain (extendVec (algebraMap k (Alg k)) z))=e →
      ‖extensionSum T.family (Algebra.ofId k (Alg k)) ψ (Fin.append z w)‖≤C*residueSize k^e := by
  choose c grid using finiteFieldConstructible_count b
  let C := 1+∑ j∈Finset.range (b+1),|c j|
  have total := Finset.sum_nonneg (s:=Finset.range (b+1)) (fun j _ ↦ abs_nonneg (c j))
  refine ⟨C,by dsimp only [C]; linarith,?_⟩
  intro k _ _ p n m T ψ size unit z w e dim
  let z' := extendVec (algebraMap k (Alg k)) z
  have arity := size.2.2.2.1.1.1
  have cost := (le_abs_self (c n)).trans (Finset.single_le_sum (fun j _ ↦ abs_nonneg (c j))
      (show n∈Finset.range (b+1) from Finset.mem_range.mpr (by omega)))
  rw [polynomialTwists_trace T unit]
  exact (endpointPhaseSum_le_card ..).trans ((grid n k (T.domain z') e (T.baseFibre_complexity size z')
    (dimAtMost_of_affineDim_le _ dim.le)).2.trans (mul_le_mul_of_nonneg_right
      (by dsimp only [C]; linarith) (pow_nonneg (Nat.cast_nonneg (Fintype.card k)) _)))

end DimensionGrowth
