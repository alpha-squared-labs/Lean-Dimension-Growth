/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.TopWeights.ArithmeticSpecialization.TopWeightArithmeticGraphFibres
public import DimensionGrowth.Proofs.WeilTheory.TraceAndWeights.ConstructibleSheaves.DeligneConstructibleGraphStrata
import StacksFrontier.AlgebraicGeometry.ProjBaseChange.Chart

/-! Equality of the whole sign-graph selector over fields of definition of
the parameter. The equality can be used before passing to geometric stalks. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory MvPolynomial
namespace DimensionGrowth.Deligne
open DimensionGrowth.Fourier BettiPhaseGraph
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

/-- Surjectivity on scheme points detects both branches and every open
in a prescribed selector tree. -/
theorem OpenClosedCut.pull_injective {X Y : Scheme.{0}} (f : Y ⟶ X) (onto : Surjective f) :
    Function.Injective (OpenClosedCut.pull f) := by
  intro T
  induction T with
  | retain => intro U eq; cases U <;> simp_all [pull]
  | discard => intro U eq; cases U <;> simp_all [pull]
  | branch O l r il ir =>
    intro U eq
    cases U with
    | retain | discard => simp [pull] at eq
    | branch V a b =>
      obtain ⟨opens,left,right⟩ := branch.inj eq
      have same : O = V := TopologicalSpace.Opens.ext (onto.1.preimage_injective
        (congrArg (fun W : Y.Opens ↦ (W : Set Y)) opens))
      rw [same,il left,ir right]

local notation "sp" f:arg => Spec.map (CommRingCat.ofHom f)

/-- Evaluation in the parameter variables commutes with scalar extension,
leaving the graph variables unchanged. -/
theorem jointParameterEvaluation_map {K E Ω : Type} [Field K] [Field E] [Field Ω]
    [Algebra K E] [Algebra E Ω] [Algebra K Ω] [IsScalarTower K E Ω] {p : ℕ} (m : ℕ) (u : Vec E p) :
    (MvPolynomial.map (algebraMap E Ω)).comp (jointParameterEvaluation (K:=K) m u) =
      jointParameterEvaluation (K:=K) m (extendVec (algebraMap E Ω) u) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [jointParameterEvaluation,jointAsFibre,← IsScalarTower.algebraMap_apply K E Ω]
  · intro i
    cases i using Fin.addCases with
    | left i => simp [jointParameterEvaluation,jointAsFibre,extendVec]
    | right i => simp [jointParameterEvaluation,jointAsFibre,-Fin.natAdd_eq_addNat]

variable {k K E : Type} [Field k] [Field K] [Field E]
    [Algebra K E] [Algebra E (Alg k)] [Algebra K (Alg k)] [IsScalarTower K E (Alg k)]
    [Algebra k E] [IsScalarTower k E (Alg k)] [IsGalois E (Alg k)] {p n : ℕ}
    (A : Phase k p n) (desc : A.definedOver) (u : Vec E p)
local notation "Ω" => Alg k
local notation "z" => extendVec (algebraMap E Ω) u
local notation "G" => graph (A.domain (z)) (A.value (z)) (A.unit (z))
local notation "cut" L:arg => canonicalSupportCut L (G) ((n+2)+1)

include desc in
/-- At a parameter defined over an intermediate field the arithmetic
specialization already equals the canonical tree over this field, so
its selection functor retains the arithmetic Frobenius action. -/
theorem arithmeticGraphSelector_fibreOverField (T : OpenClosedCut (Spec (.of (Poly K (p+(n+2))))))
    (geometric : T.pull (sp (jointParameterEvaluation (K:=K) (n+2) (z))) = cut Ω) :
    T.pull (sp (jointParameterEvaluation (K:=K) (n+2) u)) = cut E := by
  let v := sp (MvPolynomial.map (σ:=Fin (n+2)) (algebraMap E Ω))
  have base : Surjective (sp (algebraMap E Ω)) :=
    ⟨fun x ↦ ⟨Classical.arbitrary (PrimeSpectrum Ω),Subsingleton.elim _ x⟩⟩
  have sq := isPullback_SpecMap_of_isPushout _ _ _ _
    (Stacks.AlgebraicGeometry.ProjBaseChange.isPushout_mvPolynomial_map (algebraMap E Ω) (Fin (n+2)))
  have onto : Surjective v := MorphismProperty.of_isPullback (P:=@Surjective) sq base
  apply OpenClosedCut.pull_injective v onto
  rw [canonicalSupportCut_baseChange (G) (parameterGraph_stable_of_coordinates A desc (z) u rfl),
    OpenClosedCut.pull_comp]
  convert geometric using 2
  rw [← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (jointParameterEvaluation_map (K:=K) (n+2) u))

end DimensionGrowth.Deligne
