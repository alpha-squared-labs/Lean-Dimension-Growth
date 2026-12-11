/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.PhaseModels.PolynomialFamilies.FourierMarkedSelectorRestrictions
public import DimensionGrowth.Proofs.Fourier.PhaseModels.Specialization.FourierSelectedOriginalMaskCohomology

/-! The bounded mask presentation gives the finite, locally constant
cohomology of every positive row of the selected original graph. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open Stacks.EtaleCohomology Stacks.ConstantSheaf
namespace DimensionGrowth.Fourier
open BettiIncidenceBaseChange EllipticArtinSchreier Deligne KummerSign BettiPhaseGraph
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

variable {k : Type} [Field k] [Fintype k] {p n F : ℕ} (A : Phase k p n) (s : IntegralPatternFormat F)
    (θ : IntegralPatternRing (p+n+2) F s →+* Alg k) (Q : PrimeSpectrum (Poly (Alg k) p)) (D : Poly (Alg k) p)
    (T : OpenClosedCut (Spec (.of (Poly (Poly (Alg k) p ⧸ Q.asIdeal) (n+2)))))
local notation "K" => Alg k
local notation "L" => Poly (K) p ⧸ Q.asIdeal
local notation "S₀" => Localization.Away (Ideal.Quotient.mk Q.asIdeal D)
local notation "w" => (1 : Fin 2).natAdd n
local notation "r" => (0 : Fin 2).natAdd n
local notation "X₀" => markedChartRing (S₀) (w)
local notation "η" => algebraMap (L) (S₀)
local notation "T₀" => T.pull (componentSelectorFibreMap (n+2) (η))
local notation "tr" => (T₀).pull (markedChartOpen (S₀) (w))
local notation "π" => markedChartStructure (S₀) (w)
local notation "coord" i:arg => algebraMap (Poly (S₀) (n+2)) (X₀) (X i)

theorem markedGraph_lisseCompactRows (odd : ringChar k ≠ 2) (tree : ComponentGraphSelector A s θ Q D T)
    (masks : s.2 = Finset.univ) (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
    (data : ∀ a, originalParameterCellOrderData s a θ Q D ι ψ)
    [IsDomain (Localization.Away (Ideal.Quotient.mk Q.asIdeal D))]
    [Nontrivial (markedChartRing (Localization.Away (Ideal.Quotient.mk Q.asIdeal D)) ((1 : Fin 2).natAdd n))]
    (J : CompactificationOf (Over.mk (π)))
    (et : Algebra.Etale (X₀) (Cover (coord (w)))) (i : ℕ) (d : ℕᵒᵖ) :
    IsFiniteTypeLocallyConstant (characterOrder ι ψ) (Spec (.of (S₀))).smallEtaleTopology
      (PhasePair.relativeCompactCohomology (characterOrder ι ψ) (π) J
        ((selectedOrderDiagram (coord (r)) (coord (w)) (tr) ι ψ et).obj d) (i : ℤ)) := by
  have : IsDomain (X₀) := Localization.Away.isDomain (MvPolynomial.X_ne_zero (w))
  have : IsNoetherianRing (X₀) := inferInstanceAs (IsNoetherianRing (Localization.Away _))
  have char : ringChar (Alg k) ≠ 2 := (Algebra.ringChar_eq k (Alg k)) ▸ odd
  obtain ⟨c,geom,sq⟩ := originalMarkedGraph_ambientChart s θ Q D char
  apply selectedOrderCohomology_lisseOfOriginalMasks s θ Q D (coord (r)) (coord (w)) (tr) ι ψ et odd
    c (π) sq J (fun a _ ↦ data a) _ i d
  intro a _ v raw projection full
  obtain ⟨φ,fac,base,coords⟩ := markedMask_coordinates s θ Q D a c geom v raw projection
  exact ⟨φ,fac,fun t ↦ base (algebraMap k (S₀) t),coords 0,coords 1,
    markedSelector_mask A s θ Q D T tree c geom a v full,fun _ ↦ masks ▸ Finset.mem_univ _⟩

end DimensionGrowth.Fourier
