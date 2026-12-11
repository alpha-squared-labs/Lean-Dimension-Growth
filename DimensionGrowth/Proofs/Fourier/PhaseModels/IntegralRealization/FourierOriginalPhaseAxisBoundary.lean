/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.IntegralRealization.FourierOriginalPhaseAxisSections
public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffinePhaseConcentration
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Presentations.FourierPhaseProjectionBoundary

/-! Simultaneous sections of the original fibre and the dimension of the part
outside their charts. -/

@[expose] public noncomputable section
open AlgebraicGeometry MvPolynomial
namespace DimensionGrowth
open EtaleCompactSections ArtinSchreierTwist

theorem FourierAxisPrimeGroups.concentrated {k Ω E V : Type} [Field k] [Fintype k] [Field Ω]
    [Algebra k Ω] [Field E] [Algebra (RatFunc Ω) E] {phase : E}
    (groups : FourierAxisPrimeGroups k Ω E phase) [CommRing V] [IsDomain V] [Algebra Ω V]
    [Algebra.FiniteType Ω V] [Algebra k V] [IsScalarTower k Ω V] (dim : ringKrullDim V = 1)
    (i : V →+* E) (inj : Function.Injective i) (r : V) (value : i r = phase)
    (M : TauCeti.Compactification (Spec.algebraMap Ω V)) (L : Type) [Field L] [Finite L] [CharP L 2]
    (ψ : AddChar k L) (nt : ψ ≠ 1) (d : ℕ) (off : d ≠ 1) :
    Subsingleton (compactCohomology M.j (characterSheaf r (finiteEtale_fibre k V r).1 ψ) d) :=
  (groups.2.1 V dim i inj r value M).concentrated (dim ▸ zero_lt_one) L ψ nt d off

/-- A single choice of charts for the entire geometric fibre has the asserted
compact groups on every marked line and leaves a boundary of smaller dimension. -/
theorem fourier_uniformPhaseAxisBoundary (b : ℕ) :
    ∃ N, ∀ (k : Type) [Field k] [Fintype k], N < ringChar k →
      ∀ (p n m : ℕ) (T : Twists k p n m), T.size b → ∀ z w (e : ℕ),
        affineDim (T.domain z) = ↑(e+1 : ℕ) → w ∉ T.levelExceptions (e+1) z →
        let S := T.domain z
        let P := T.phasePolynomial z w
        let I := {C | topComponent S C (e+1)}
        ∃ (y : I → Fin (e+1) → Poly (Alg k) n) (t : I → Fin (e+1)) (g : I → Poly (Alg k) (e+1)),
          (∀ C, FourierPhaseProjectionChartData S C.val P (e+1) N C.property.2.1 (y C) (t C) (g C) ∧
            FourierPhaseAxisSections C.val P (y C) (t C) (g C)) ∧
          let U := fun C : I ↦ {x ∈ C.val | eval x (aeval (y C) (g C)) ≠ 0}
          (∀ C, U C ⊆ S) ∧ Pairwise (fun C C' ↦ Disjoint (U C) (U C')) ∧
            dimAtMost (zeroLocus (Alg k) (vanishingIdeal (Alg k) S) \ ⋃ C, U C) e := by
  obtain ⟨N,h⟩ := fourier_uniformOriginalPhaseAxisSections b
  refine ⟨N,?_⟩
  intro k _ _ high p n m T size z w e dim out S P I
  choose y t g charts using fun C : I ↦ h k high p n m T size z w (e+1) (Nat.succ_pos e) dim out C.val C.property
  exact ⟨y,t,g,charts,fourierPhaseProjectionChart_boundary dim y t g (fun C ↦ (charts C).1)⟩

end DimensionGrowth
