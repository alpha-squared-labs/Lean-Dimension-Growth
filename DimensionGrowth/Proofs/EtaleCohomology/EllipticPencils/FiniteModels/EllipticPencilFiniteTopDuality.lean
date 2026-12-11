/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.FiniteModels.EllipticPencilFiniteDualAnnihilator
public import DimensionGrowth.Proofs.EtaleCohomology.CompactSupports.Constructions.EtaleCompactDualEvaluation
public import DimensionGrowth.Proofs.EtaleCohomology.EllipticPencils.Cohomology.EllipticPencilCompactAdic

/-! To dispose of the top compact cohomology after specialization, it is
enough that the genuine evaluations at each finite level detect compact
classes. No compatible traces, compatible lifts of global forms, or
duality for an inverse limit are required for the implication. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial Opposite
open scoped Classical
namespace DimensionGrowth.FixedSquareEllipticOpen
open EllipticArtinSchreier ArtinSchreierTwist.FiniteCoefficients EtaleCompactSections

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra k K]
  [NeZero (2:K)] [NeZero (3:K)] (m d e : K)
  (C : TauCeti.Compactification (parameterStructure (fixedSquareDiscriminant m d e)))
local notation "Λ" => Integral k
local notation "L" n => levelGlobalDualForm (k := k) m d e n

/-- Detection of degree-two compact classes by the finite-level evaluations.
Each evaluation maps into the compact cohomology of the constant group ring
on the same geometric open. -/
def TopDualDetectionAt (n : ℕ) : Prop :=
  ∀ x : compactLevelModule k m d e C n 2,
    (∀ a : L n, compactEvaluation C.j a 2 x = 0) → x = 0

abbrev FiniteTopDualDetection : Prop := ∀ n, TopDualDetectionAt (k := k) m d e C n

theorem compactTop_fixedScalar_at {u : Λ} (n : ℕ)
    (invariant : ∀ a : L n, (modPow k n u • 𝟙 (torsionTwistedDual m d e n k)) ≫ a = a)
    (detect : TopDualDetectionAt (k := k) m d e C n)
    (x : compactIntegralLevel k m d e C n 2) : u • x = x := by
  apply sub_eq_zero.mp
  apply detect
  intro a
  let y : compactLevelModule k m d e C n 2 := x
  have fixed := compactEvaluation_scalar C.j a (modPow k n u) 2 y
  rw [invariant a] at fixed
  exact ((compactEvaluation C.j a 2).map_sub (modPow k n u • y) y).trans (sub_eq_zero.mpr fixed)

variable (f : FixedSquareEllipticOpen.Ring m d e →+* RatFunc K)
  (over : f.comp (algebraMap K[X] (FixedSquareEllipticOpen.Ring m d e)) =
    eval₂RingHom (algebraMap K (RatFunc K)) RatFunc.X)
  {z : GenericPoint K} (root : z ^ Fintype.card k - z = algebraMap (RatFunc K) (GenericPoint K) RatFunc.X)
  (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ)
  {p : ℕ} [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]

include over root in
/-- A single translation fixes every top compact class at every finite
precision if ordinary finite-level curve duality detects those classes. -/
theorem compactTop_fixedScalar_of_finiteDetection (large : 3 < p) (nt : ψ ≠ 1)
    (detect : FiniteTopDualDetection (k := k) m d e C) :
    ∃ u : Λ, specialize k ι ψ u ≠ 1 ∧
      ∀ n (x : compactIntegralLevel k m d e C n 2), u • x = x := by
  obtain ⟨u, h, _, invariant⟩ := levelGlobalDualForms_translation m d e f over root ι ψ large nt
  exact ⟨u,h,fun n ↦ compactTop_fixedScalar_at m d e C n (invariant n) (detect n)⟩

include over root in
theorem compactSecond_zero_of_finiteDetection (large : 3 < p) (nt : ψ ≠ 1)
    (detect : FiniteTopDualDetection (k := k) m d e C) :
    IsZero (specializedCompactCohomology k m d e C ι ψ 2) := by
  obtain ⟨u, nontriv, fixed⟩ := compactTop_fixedScalar_of_finiteDetection m d e C f over root ι ψ large nt detect
  apply extendScalars_zero_of_fixedScalar (specialize k ι ψ) _ nontriv
  let V := compactIntegralDiagram k m d e C 2
  intro x
  apply Concrete.limit_ext V
  intro i
  exact ((limit.π V i).hom.map_smul u x).trans (fixed i.unop ((limit.π V i) x))

end DimensionGrowth.FixedSquareEllipticOpen
