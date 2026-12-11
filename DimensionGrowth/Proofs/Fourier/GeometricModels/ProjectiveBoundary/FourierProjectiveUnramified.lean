/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.CurveSystems.Models.FourierCurveReduction
public import DimensionGrowth.Proofs.Fourier.GeometricModels.ProjectiveBoundary.FourierProjectiveLineFundamentalGroup

/-! Finite locally constant sheaves on the complete geometric parameter line. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
namespace DimensionGrowth.Fourier
open EtaleCompactSections EtaleCompactSections.ParameterProjectiveLine
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] MvPolynomial.gradedAlgebra
variable (K : Type) [Field K] [IsAlgClosed K]
local instance : IsIntegral (binaryProjectiveLine K) := lineIntegral K

theorem projectiveLine_trivialFundamentalGroup (x : GeometricPoint (binaryProjectiveLine K)) :
    Subsingleton (EtaleFundamentalGroup (binaryProjectiveLine K) x) :=
  genusZero_projectiveLine_fundamentalGroup K (lineDimension K) x

/-- Finite locally constant sheaves on the entire geometric projective line
are constant in their original coefficient universe, in every rank. -/
theorem projectiveLine_smallSystem_constant {S : Type} [Field S]
    (x : GeometricPoint (binaryProjectiveLine K))
    (F : Sheaf (binaryProjectiveLine K).smallEtaleTopology (ModuleCat.{0} S))
    (lisse : ftlcProperty _ S (liftedResidualSystem F))
    (N : ModuleCat.{0} S) [Module.Finite S N]
    (rank : residualMonodromyRank x (liftedResidualSystem F) = finrank S N) :
    Nonempty (F ≅ (constantSheaf _ _).obj N) := by
  let := projectiveLine_trivialFundamentalGroup K x
  apply smallSystem_constant_of_trivialMonodromy (puncturedLine_unibranch K (𝟙 _)) x F lisse N rank
  intro σ
  rw [Subsingleton.elim σ 1, map_one]

/-- The compact Euler characteristic of an arbitrary finite locally constant
module sheaf on the complete geometric line is twice its geometric rank. -/
theorem projectiveLine_lisseEuler [NeZero (2 : K)] {S : Type} [Field S] [Finite S] [CharP S 2]
    (x : GeometricPoint (binaryProjectiveLine K))
    (F : Sheaf (binaryProjectiveLine K).smallEtaleTopology (ModuleCat.{0} S))
    (lisse : ftlcProperty _ S (liftedResidualSystem F)) :
    (finrank S ((fourierCompactModuleFunctor (𝟙 (binaryProjectiveLine K)) S 0).obj F) : ℤ) -
      finrank S ((fourierCompactModuleFunctor (𝟙 (binaryProjectiveLine K)) S 1).obj F) +
      finrank S ((fourierCompactModuleFunctor (𝟙 (binaryProjectiveLine K)) S 2).obj F) =
      (residualMonodromyRank x (liftedResidualSystem F) : ℤ) * 2 := by
  let r := residualMonodromyRank x (liftedResidualSystem F)
  let N := ModuleCat.of S (Fin r → S)
  let j := 𝟙 (binaryProjectiveLine K)
  have rank : finrank S N = r := Module.finrank_fin_fun S
  obtain ⟨e⟩ := projectiveLine_smallSystem_constant K x F lisse N rank.symm
  have eq (i : ℕ) : finrank S ((fourierCompactModuleFunctor j S i).obj F) =
      finrank S (constantCompactGroup j N i) :=
    ((fourierCompactModuleFunctor j S i).mapIso e).toLinearEquiv.finrank_eq
  have : IsEmpty (punctures K j) := ⟨fun y ↦ y.property ⟨y.val, rfl⟩⟩
  rw [eq, eq, eq, constantCurveEuler K j S N, rank, Nat.card_of_isEmpty]
  simp [r]

attribute [local instance] CurveReduction.ring CurveReduction.localRing CurveReduction.coefficients
  CurveReduction.residueFinite CurveReduction.residueCharacteristic CurveReduction.additive CurveReduction.moduleSpace
  CurveReduction.free CurveReduction.finite

variable {E : EtaleData} {k : Type} [Field k] [Fintype k] [NeZero (2 : Alg k)]
    {L : E.curveSystem k ∅} (Q : CurveReduction E L)
local notation "κ" => IsLocalRing.ResidueField Q.R
local notation "C" => binaryProjectiveLine (Alg k)

/-- The integral curve formula with empty boundary follows for every lisse
residual system compared to the specialized compact complex. -/
theorem CurveReduction.curveFormula_of_projectiveLine (x : GeometricPoint (C))
    (F : Sheaf (C).smallEtaleTopology (ModuleCat.{0} (κ)))
    (lisse : ftlcProperty _ (κ) (liftedResidualSystem F))
    (rank : residualMonodromyRank x (liftedResidualSystem F) = finrank Q.R Q.V)
    (low : ∀ d : Fin 3, Nonempty (((specializeComplex (IsLocalRing.residue Q.R) Q.C).homology (d.val : ℤ)) ≃ₗ[κ]
      (fourierCompactModuleFunctor (𝟙 (C)) (κ) d.val).obj F))
    (off : ∀ i : ℤ, i < 0 ∨ 2 < i → IsZero ((specializeComplex (IsLocalRing.residue Q.R) Q.C).homology i)) :
    CurveFormula E L := by
  let : IsEmpty (punctures (Alg k) (𝟙 (C))) := ⟨fun y ↦ y.property ⟨y.val, rfl⟩⟩
  have group := projectiveLine_trivialFundamentalGroup (Alg k) x
  apply Q.curveFormula_of_trivialResidualMonodromy (𝟙 (C)) (Equiv.equivOfIsEmpty _ _) x F lisse rank _ _ low off
  · intro σ
    rw [Subsingleton.elim σ 1, map_one]
  · intro y
    exact isEmptyElim y

end DimensionGrowth.Fourier
